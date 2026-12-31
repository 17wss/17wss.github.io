(() => {
  'use strict';

  const root = document.getElementById('netwalk-playable');
  if (!root) return;

  // MobaXterm net.c bitmask convention: R=1, U=2, L=4, D=8
  const DIR_R = 1, DIR_U = 2, DIR_L = 4, DIR_D = 8;
  const DIRS = [
    { bit: DIR_R, opp: DIR_L, dr: 0, dc: 1 },
    { bit: DIR_U, opp: DIR_D, dr: -1, dc: 0 },
    { bit: DIR_L, opp: DIR_R, dr: 0, dc: -1 },
    { bit: DIR_D, opp: DIR_U, dr: 1, dc: 0 }
  ];

  // Degree <= 3 tile shapes only (Pin, Straight, Elbow, T-Junction)
  const SHAPE_ROTS = {
    1: [1, 2, 4, 8],          // Pin (deg 1)
    2: [5, 10],               // Straight (deg 2)
    3: [3, 6, 12, 9],         // Elbow (deg 2)
    4: [7, 14, 13, 11]        // T-Junction (deg 3)
  };
  const MASK_TO_SHAPE = new Uint8Array(16);
  for (const [s, arr] of Object.entries(SHAPE_ROTS)) {
    for (const m of arr) MASK_TO_SHAPE[m] = Number(s);
  }

  function rotCW(m) {
    return ((m & 2) ? 1 : 0) | ((m & 1) ? 8 : 0) | ((m & 8) ? 4 : 0) | ((m & 4) ? 2 : 0);
  }
  function rotCCW(m) {
    return ((m & 1) ? 2 : 0) | ((m & 2) ? 4 : 0) | ((m & 4) ? 8 : 0) | ((m & 8) ? 1 : 0);
  }
  function popcnt4(m) {
    return ((m & 1) ? 1 : 0) + ((m & 2) ? 1 : 0) + ((m & 4) ? 1 : 0) + ((m & 8) ? 1 : 0);
  }

  function getNeighbor(r, c, d, W, H, wrap) {
    let nr = r + d.dr;
    let nc = c + d.dc;
    if (wrap) {
      nr = (nr + H) % H;
      nc = (nc + W) % W;
      return nr * W + nc;
    }
    if (nr < 0 || nr >= H || nc < 0 || nc >= W) return -1;
    return nr * W + nc;
  }

  // MobaXterm Edge-Prim spanning tree generator (degree <= 3)
  function generateRawTree(W, H, wrap) {
    const N = W * H;
    for (let attempt = 0; attempt < 60; attempt++) {
      const mask = new Uint8Array(N);
      const deg = new Uint8Array(N);
      const vis = new Uint8Array(N);
      const start = Math.floor(H / 2) * W + Math.floor(W / 2);
      vis[start] = 1;
      let visCount = 1;

      const pool = [];
      const pushEdges = (u) => {
        const r = Math.floor(u / W), c = u % W;
        for (let di = 0; di < 4; di++) {
          const v = getNeighbor(r, c, DIRS[di], W, H, wrap);
          if (v !== -1 && !vis[v]) pool.push((u << 2) | di);
        }
      };
      pushEdges(start);

      while (pool.length > 0 && visCount < N) {
        const idx = Math.floor(Math.random() * pool.length);
        const packed = pool[idx];
        pool[idx] = pool[pool.length - 1];
        pool.pop();

        const u = packed >> 2;
        const di = packed & 3;
        if (deg[u] >= 3) continue;
        const r = Math.floor(u / W), c = u % W;
        const v = getNeighbor(r, c, DIRS[di], W, H, wrap);
        if (v === -1 || vis[v]) continue;

        mask[u] |= DIRS[di].bit;
        mask[v] |= DIRS[di].opp;
        deg[u]++;
        deg[v]++;
        vis[v] = 1;
        visCount++;
        pushEdges(v);
      }

      if (visCount === N) return mask;
    }
    return null;
  }

  // Fast exact uniqueness checker (constraint prop + MRV, stops once >= 2 solutions)
  function countSolutionsUpTo2(W, H, wrap, shapes, maxNodes = 8000) {
    const N = W * H;
    const initDom = new Array(N);
    for (let u = 0; u < N; u++) {
      const r = Math.floor(u / W), c = u % W;
      const rots = SHAPE_ROTS[shapes[u]];
      const valid = [];
      for (const m of rots) {
        if (!wrap) {
          if (r === 0 && (m & DIR_U)) continue;
          if (r === H - 1 && (m & DIR_D)) continue;
          if (c === 0 && (m & DIR_L)) continue;
          if (c === W - 1 && (m & DIR_R)) continue;
        }
        valid.push(m);
      }
      if (valid.length === 0) return 0;
      initDom[u] = valid;
    }

    if (N > 2) {
      for (let u = 0; u < N; u++) {
        if (shapes[u] !== 1) continue;
        const r = Math.floor(u / W), c = u % W;
        let opts = initDom[u];
        for (const d of DIRS) {
          const v = getNeighbor(r, c, d, W, H, wrap);
          if (v !== -1 && shapes[v] === 1) {
            opts = opts.filter((m) => (m & d.bit) === 0);
          }
        }
        if (opts.length === 0) return 0;
        initDom[u] = opts;
      }
    }

    const par = new Int32Array(N);
    function find(x) {
      while (par[x] !== x) { par[x] = par[par[x]]; x = par[x]; }
      return x;
    }

    function isSpanningTree(dom) {
      for (let i = 0; i < N; i++) par[i] = i;
      let edges = 0;
      for (let u = 0; u < N; u++) {
        const m = dom[u][0];
        const r = Math.floor(u / W), c = u % W;
        for (const di of [0, 3]) {
          const d = DIRS[di];
          const v = getNeighbor(r, c, d, W, H, wrap);
          if (v === -1) {
            if (m & d.bit) return false;
            continue;
          }
          const hasU = (m & d.bit) !== 0;
          const hasV = (dom[v][0] & d.opp) !== 0;
          if (hasU !== hasV) return false;
          if (hasU) {
            const a = find(u), b = find(v);
            if (a === b) return false;
            par[a] = b;
            edges++;
          }
        }
      }
      return edges === N - 1;
    }

    function propagate(dom) {
      const q = [];
      const inQ = new Uint8Array(N);
      for (let u = 0; u < N; u++) { q.push(u); inQ[u] = 1; }
      let head = 0;
      while (head < q.length) {
        const u = q[head++];
        inQ[u] = 0;
        const opts = dom[u];
        let must = 15, can = 0;
        for (let i = 0; i < opts.length; i++) {
          must &= opts[i];
          can |= opts[i];
        }
        const r = Math.floor(u / W), c = u % W;
        for (const d of DIRS) {
          const v = getNeighbor(r, c, d, W, H, wrap);
          if (v === -1) continue;
          const forceOn = (must & d.bit) !== 0;
          const forceOff = (can & d.bit) === 0;
          if (!forceOn && !forceOff) continue;
          const vOpts = dom[v];
          let changed = false;
          const next = [];
          for (let i = 0; i < vOpts.length; i++) {
            const has = (vOpts[i] & d.opp) !== 0;
            if ((forceOn && has) || (forceOff && !has)) next.push(vOpts[i]);
            else changed = true;
          }
          if (next.length === 0) return null;
          if (changed) {
            dom[v] = next;
            if (!inQ[v]) { inQ[v] = 1; q.push(v); }
          }
        }
      }
      for (let i = 0; i < N; i++) par[i] = i;
      for (let u = 0; u < N; u++) {
        if (dom[u].length !== 1) continue;
        const m = dom[u][0];
        const r = Math.floor(u / W), c = u % W;
        for (const di of [0, 3]) {
          const d = DIRS[di];
          if (!(m & d.bit)) continue;
          const v = getNeighbor(r, c, d, W, H, wrap);
          if (v === -1 || dom[v].length !== 1) continue;
          if (!(dom[v][0] & d.opp)) return null;
          const a = find(u), b = find(v);
          if (a === b) return null;
          par[a] = b;
        }
      }
      return dom;
    }

    let sols = 0;
    let nodes = 0;
    let aborted = false;

    function dfs(dom) {
      if (sols >= 2 || aborted) return;
      if (++nodes > maxNodes) { aborted = true; return; }
      const p = propagate(dom);
      if (!p) return;

      let best = -1, bestLen = 99;
      for (let u = 0; u < N; u++) {
        const l = p[u].length;
        if (l > 1 && l < bestLen) {
          bestLen = l;
          best = u;
          if (l === 2) break;
        }
      }
      if (best === -1) {
        if (isSpanningTree(p)) sols++;
        return;
      }
      const choices = p[best];
      for (let i = 0; i < choices.length; i++) {
        const nextDom = p.slice();
        nextDom[best] = [choices[i]];
        dfs(nextDom);
        if (sols >= 2 || aborted) return;
      }
    }

    dfs(initDom);
    return aborted ? -1 : sols;
  }

  function generateUniquePuzzle(W, H, wrap) {
    const N = W * H;
    let fallback = null;
    const tries = W <= 5 ? 50 : (W <= 7 ? 35 : 22);
    for (let t = 0; t < tries; t++) {
      const tree = generateRawTree(W, H, wrap);
      if (!tree) continue;
      if (!fallback) fallback = tree;
      const shapes = new Uint8Array(N);
      for (let i = 0; i < N; i++) shapes[i] = MASK_TO_SHAPE[tree[i]];
      const cnt = countSolutionsUpTo2(W, H, wrap, shapes, W <= 7 ? 6000 : 12000);
      if (cnt === 1) return { sol: tree, unique: true };
    }
    return { sol: fallback, unique: false };
  }

  function scrambleFromSolution(sol, W, H, wrap) {
    const N = W * H;
    const scr = new Uint8Array(N);
    for (let i = 0; i < N; i++) {
      const rots = SHAPE_ROTS[MASK_TO_SHAPE[sol[i]]];
      let m = sol[i];
      if (Math.random() < 0.78 && rots.length > 1) {
        const others = rots.filter((x) => x !== sol[i]);
        m = others[Math.floor(Math.random() * others.length)];
      } else {
        m = rots[Math.floor(Math.random() * rots.length)];
      }
      scr[i] = m;
    }
    if (analyzeBoard(scr, W, H, wrap).solved) {
      scr[0] = rotCW(scr[0]);
    }
    return scr;
  }

  // Analyze board: powered tiles + BFS distances from server, exact cycle edges (Tarjan bridges), win status
  function analyzeBoard(grid, W, H, wrap) {
    const N = W * H;
    const server = Math.floor(H / 2) * W + Math.floor(W / 2);

    const adj = Array.from({ length: N }, () => []);
    const edges = [];
    let looseEnds = 0;

    for (let u = 0; u < N; u++) {
      const m = grid[u];
      const r = Math.floor(u / W), c = u % W;
      for (let di = 0; di < 4; di++) {
        const d = DIRS[di];
        if (!(m & d.bit)) continue;
        const v = getNeighbor(r, c, d, W, H, wrap);
        if (v === -1) {
          looseEnds++;
          continue;
        }
        if (!(grid[v] & d.opp)) {
          looseEnds++;
          continue;
        }
        if (di === 0 || di === 3) {
          const eid = edges.length;
          edges.push({ u, v, bitU: d.bit, bitV: d.opp });
          adj[u].push({ to: v, eid });
          adj[v].push({ to: u, eid });
        }
      }
    }

    const powered = new Uint8Array(N);
    const dist = new Int16Array(N).fill(-1);
    const q = [server];
    powered[server] = 1;
    dist[server] = 0;
    let poweredCount = 1;
    let maxDist = 0;
    for (let head = 0; head < q.length; head++) {
      const u = q[head];
      for (const e of adj[u]) {
        if (!powered[e.to]) {
          powered[e.to] = 1;
          dist[e.to] = dist[u] + 1;
          if (dist[e.to] > maxDist) maxDist = dist[e.to];
          poweredCount++;
          q.push(e.to);
        }
      }
    }

    const disc = new Int32Array(N).fill(-1);
    const low = new Int32Array(N);
    const isBridge = new Uint8Array(edges.length);
    let timer = 0;

    function tarjan(start) {
      const stack = [{ u: start, peid: -1, idx: 0 }];
      disc[start] = low[start] = timer++;
      while (stack.length > 0) {
        const top = stack[stack.length - 1];
        const u = top.u;
        if (top.idx < adj[u].length) {
          const { to, eid } = adj[u][top.idx++];
          if (eid === top.peid) continue;
          if (disc[to] === -1) {
            disc[to] = low[to] = timer++;
            stack.push({ u: to, peid: eid, idx: 0 });
          } else if (disc[to] < low[u]) {
            low[u] = disc[to];
          }
        } else {
          stack.pop();
          if (stack.length > 0) {
            const p = stack[stack.length - 1];
            if (low[u] < low[p.u]) low[p.u] = low[u];
            if (low[u] > disc[p.u]) isBridge[top.peid] = 1;
          }
        }
      }
    }

    for (let i = 0; i < N; i++) {
      if (disc[i] === -1) tarjan(i);
    }

    const cyclePortMask = new Uint8Array(N);
    let hasCycle = false;
    for (let eid = 0; eid < edges.length; eid++) {
      if (!isBridge[eid]) {
        hasCycle = true;
        cyclePortMask[edges[eid].u] |= edges[eid].bitU;
        cyclePortMask[edges[eid].v] |= edges[eid].bitV;
      }
    }

    const solved = !hasCycle && looseEnds === 0 && poweredCount === N && edges.length === N - 1;
    return { server, powered, poweredCount, dist, maxDist, cyclePortMask, hasCycle, looseEnds, solved };
  }

  // Build widget DOM (clean toolbar: sizes, Wrap, Reset, Solve, New; no Lock Mode, no Move Count, no keyboard/help text)
  root.innerHTML = `
    <div class="nwg-card">
      <div class="nwg-toolbar">
        <div class="nwg-seg" role="group" aria-label="Board size">
          <button type="button" class="nwg-btn nwg-size active" data-size="5">5&times;5</button>
          <button type="button" class="nwg-btn nwg-size" data-size="7">7&times;7</button>
          <button type="button" class="nwg-btn nwg-size" data-size="9">9&times;9</button>
        </div>
        <button type="button" class="nwg-btn" data-action="wrap" aria-pressed="false">Wrap: Off</button>
        <span class="nwg-spacer"></span>
        <button type="button" class="nwg-btn" data-action="reset">Reset</button>
        <button type="button" class="nwg-btn" data-action="solve">Solve</button>
        <button type="button" class="nwg-btn nwg-primary" data-action="new">New</button>
      </div>
      <div class="nwg-stage">
        <canvas class="nwg-canvas" aria-label="Playable Netwalk puzzle board"></canvas>
      </div>
      <div class="nwg-status">
        <span class="nwg-stat" data-role="powered">Powered: 0 / 25</span>
        <span class="nwg-badge" data-role="badge">Unique solution</span>
      </div>
    </div>
  `;

  const canvas = root.querySelector('.nwg-canvas');
  const ctx = canvas.getContext('2d');
  const elPowered = root.querySelector('[data-role="powered"]');
  const elBadge = root.querySelector('[data-role="badge"]');
  const btnWrap = root.querySelector('[data-action="wrap"]');
  const sizeBtns = Array.from(root.querySelectorAll('.nwg-size'));

  // Curated instant-load 100% unique 5x5 starter board
  const STARTER_5X5_SOL = new Uint8Array([
    1, 12, 8, 9, 4,
    8, 11, 6, 10, 8,
    3, 7, 12, 11, 6,
    9, 4, 3, 14, 8,
    2, 1, 5, 6, 2
  ]);

  let W = 5, H = 5, wrap = false;
  let solution = null;
  let initialScramble = null;
  let grid = null;
  let locked = null;
  let isUnique = true;
  let wasSolved = false;
  let hoverIdx = -1;
  let animAngles = null;
  let rafId = 0;
  let lastFrameTime = 0;
  let cellSize = 68;
  let pad = 8;

  // Victory animation state: BFS power-surge wave + celebratory sparkle burst
  let winAnim = null;

  function triggerWinAnimation(info) {
    const boardPx = W * cellSize;
    const totalPx = boardPx + pad * 2;
    const colors = ['#06b6d4', '#10b981', '#3b82f6', '#f59e0b', '#00e5ff'];
    const particles = [];
    const sr = Math.floor(info.server / W);
    const sc = info.server % W;
    const ox = pad + (sc + 0.5) * cellSize;
    const oy = pad + (sr + 0.5) * cellSize;

    // Emit sparkles from the central server + terminal endpoints
    const sources = [{ x: ox, y: oy, count: 22 }];
    for (let u = 0; u < W * H; u++) {
      if (u !== info.server && popcnt4(grid[u]) === 1) {
        const r = Math.floor(u / W), c = u % W;
        sources.push({
          x: pad + (c + 0.5) * cellSize,
          y: pad + (r + 0.5) * cellSize,
          count: 4
        });
      }
    }

    for (const src of sources) {
      for (let i = 0; i < src.count; i++) {
        const ang = Math.random() * Math.PI * 2;
        const spd = 45 + Math.random() * 140;
        particles.push({
          x: src.x,
          y: src.y,
          vx: Math.cos(ang) * spd,
          vy: Math.sin(ang) * spd - 35,
          size: 3 + Math.random() * 4,
          rot: Math.random() * Math.PI * 2,
          vrot: (Math.random() - 0.5) * 10,
          color: colors[Math.floor(Math.random() * colors.length)],
          life: 0,
          maxLife: 0.75 + Math.random() * 0.55
        });
      }
    }

    winAnim = {
      elapsed: 0,
      duration: 1.45,
      dist: info.dist,
      maxDist: Math.max(1, info.maxDist),
      totalPx,
      particles
    };
    scheduleAnim();
  }

  function clearWinAnimation() {
    winAnim = null;
  }

  function verifyStarterOrGenerate() {
    const check = analyzeBoard(STARTER_5X5_SOL, 5, 5, false);
    if (check.solved) {
      const shapes = new Uint8Array(25);
      for (let i = 0; i < 25; i++) shapes[i] = MASK_TO_SHAPE[STARTER_5X5_SOL[i]];
      if (countSolutionsUpTo2(5, 5, false, shapes, 6000) === 1) {
        return { sol: STARTER_5X5_SOL.slice(), unique: true };
      }
    }
    return generateUniquePuzzle(5, 5, false);
  }

  function startPuzzle(useStarter = false) {
    clearWinAnimation();
    const res = useStarter ? verifyStarterOrGenerate() : generateUniquePuzzle(W, H, wrap);
    solution = res.sol;
    isUnique = res.unique;
    initialScramble = scrambleFromSolution(solution, W, H, wrap);
    grid = initialScramble.slice();
    locked = new Uint8Array(W * H);
    animAngles = new Float32Array(W * H);
    wasSolved = false;
    resizeCanvas();
    updateUIAndDraw();
  }

  function resizeCanvas() {
    const maxBoardPx = W === 5 ? 340 : (W === 7 ? 378 : 396);
    const avail = Math.min(maxBoardPx, Math.max(260, root.clientWidth - 40));
    cellSize = Math.floor(avail / W);
    pad = wrap ? 6 : 8;
    const cssSize = W * cellSize + pad * 2;
    const dpr = Math.min(window.devicePixelRatio || 1, 2);
    canvas.style.width = cssSize + 'px';
    canvas.style.height = cssSize + 'px';
    canvas.width = Math.round(cssSize * dpr);
    canvas.height = Math.round(cssSize * dpr);
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  }

  function screenToCell(clientX, clientY) {
    const rect = canvas.getBoundingClientRect();
    const x = clientX - rect.left - pad;
    const y = clientY - rect.top - pad;
    const c = Math.floor(x / cellSize);
    const r = Math.floor(y / cellSize);
    if (r < 0 || r >= H || c < 0 || c >= W) return -1;
    return r * W + c;
  }

  function rotateTile(idx, clockwise) {
    if (idx < 0 || idx >= W * H) return;
    if (locked[idx]) return;
    grid[idx] = clockwise ? rotCW(grid[idx]) : rotCCW(grid[idx]);
    animAngles[idx] += clockwise ? -Math.PI / 2 : Math.PI / 2;
    updateUIAndDraw();
    scheduleAnim();
  }

  function toggleLock(idx) {
    if (idx < 0 || idx >= W * H) return;
    locked[idx] = locked[idx] ? 0 : 1;
    updateUIAndDraw();
  }

  function scheduleAnim() {
    if (rafId) return;
    lastFrameTime = 0;
    rafId = requestAnimationFrame(stepAnim);
  }

  function stepAnim(now) {
    rafId = 0;
    if (!lastFrameTime) lastFrameTime = now;
    const dtMs = Math.max(0, Math.min(40, now - lastFrameTime));
    const dt = dtMs / 1000;
    lastFrameTime = now;
    const decay = Math.exp(-dtMs / 26);

    let active = false;
    for (let i = 0; i < animAngles.length; i++) {
      if (Math.abs(animAngles[i]) > 0.015) {
        animAngles[i] *= decay;
        active = true;
      } else {
        animAngles[i] = 0;
      }
    }

    if (winAnim) {
      winAnim.elapsed = Math.max(0, winAnim.elapsed + dt);
      for (const p of winAnim.particles) {
        p.life += dt;
        p.x += p.vx * dt;
        p.y += p.vy * dt;
        p.vy += 220 * dt; // gentle gravity
        p.vx *= 0.98;
        p.rot += p.vrot * dt;
      }
      if (winAnim.elapsed < winAnim.duration) {
        active = true;
      } else {
        winAnim = null;
      }
    }

    drawBoard(analyzeBoard(grid, W, H, wrap));
    if (active) {
      rafId = requestAnimationFrame(stepAnim);
    }
  }

  function updateUIAndDraw() {
    const info = analyzeBoard(grid, W, H, wrap);
    elPowered.textContent = `Powered: ${info.poweredCount} / ${W * H}`;

    elBadge.className = 'nwg-badge';
    if (info.solved) {
      elBadge.classList.add('nwg-badge-win');
      elBadge.textContent = 'Solved!';
      if (!wasSolved) {
        wasSolved = true;
        triggerWinAnimation(info);
      }
    } else {
      wasSolved = false;
      clearWinAnimation();
      if (info.hasCycle) {
        elBadge.classList.add('nwg-badge-err');
        elBadge.textContent = 'Loop detected!';
      } else {
        elBadge.textContent = isUnique ? 'Unique solution' : 'Valid spanning tree';
      }
    }
    drawBoard(info);
  }

  function drawBoard(info) {
    const boardPx = W * cellSize;
    const totalPx = boardPx + pad * 2;
    ctx.clearRect(0, 0, totalPx, totalPx);

    const wOut = Math.max(5.5, Math.round(cellSize * 0.145));
    const wIn = Math.max(3.5, Math.round(cellSize * 0.092));

    // Compute wave front progress (0 .. maxDist + 2) during win animation
    const waveFront = winAnim ? (winAnim.elapsed / 0.72) * (winAnim.maxDist + 2) : -1;

    for (let r = 0; r < H; r++) {
      for (let c = 0; c < W; c++) {
        const u = r * W + c;
        const x0 = pad + c * cellSize;
        const y0 = pad + r * cellSize;
        const cx = x0 + cellSize / 2;
        const cy = y0 + cellSize / 2;

        // Per-tile victory surge intensity (0..1 bell curve as BFS wave passes tile)
        let surge = 0;
        if (winAnim && winAnim.dist[u] >= 0) {
          const delta = waveFront - winAnim.dist[u];
          if (delta > 0 && delta < 2.2) {
            surge = Math.sin((delta / 2.2) * Math.PI);
          }
        }

        let bg = '#f0f0f0';
        if (info.solved) bg = '#e6faf0';
        else if (locked[u]) bg = '#dcdcdc';
        else if (u === hoverIdx) bg = '#f8fafc';

        ctx.fillStyle = bg;
        ctx.fillRect(x0, y0, cellSize, cellSize);

        // Luminous emerald/cyan tile pulse during BFS victory ripple
        if (surge > 0.01) {
          ctx.fillStyle = `rgba(16, 185, 129, ${(surge * 0.34).toFixed(3)})`;
          ctx.fillRect(x0, y0, cellSize, cellSize);
        }

        ctx.strokeStyle = '#a3a3a3';
        ctx.lineWidth = 1;
        ctx.strokeRect(x0 + 0.5, y0 + 0.5, cellSize - 1, cellSize - 1);

        if (locked[u]) {
          ctx.fillStyle = '#94a3b8';
          const d = 3.5;
          ctx.fillRect(x0 + 3, y0 + 3, d, d);
          ctx.fillRect(x0 + cellSize - 3 - d, y0 + 3, d, d);
          ctx.fillRect(x0 + 3, y0 + cellSize - 3 - d, d, d);
          ctx.fillRect(x0 + cellSize - 3 - d, y0 + cellSize - 3 - d, d, d);
        }

        const m = grid[u];
        const isPow = info.powered[u] === 1;
        const cycMask = info.cyclePortMask[u];
        const isServer = u === info.server;
        const isPin = popcnt4(m) === 1 && !isServer;
        const half = cellSize / 2;

        ctx.save();
        ctx.beginPath();
        ctx.rect(x0 + 1, y0 + 1, cellSize - 2, cellSize - 2);
        ctx.clip();
        ctx.translate(cx, cy);
        if (animAngles[u]) ctx.rotate(animAngles[u]);

        // Outer black wire strokes
        ctx.strokeStyle = '#000000';
        ctx.lineWidth = wOut;
        ctx.lineCap = 'butt';
        ctx.beginPath();
        if (m & DIR_R) { ctx.moveTo(0, 0); ctx.lineTo(half, 0); }
        if (m & DIR_U) { ctx.moveTo(0, 0); ctx.lineTo(0, -half); }
        if (m & DIR_L) { ctx.moveTo(0, 0); ctx.lineTo(-half, 0); }
        if (m & DIR_D) { ctx.moveTo(0, 0); ctx.lineTo(0, half); }
        ctx.stroke();

        ctx.fillStyle = '#000000';
        ctx.fillRect(-wOut / 2, -wOut / 2, wOut, wOut);

        const portColor = (bit) => {
          if (cycMask & bit) return '#ff3030';
          if (surge > 0.35) return '#ccffff';
          return isPow ? '#00ffff' : '#94a3b8';
        };
        ctx.lineWidth = wIn;
        const ports = [
          [DIR_R, half, 0],
          [DIR_U, 0, -half],
          [DIR_L, -half, 0],
          [DIR_D, 0, half]
        ];
        for (const [bit, tx, ty] of ports) {
          if (!(m & bit)) continue;
          ctx.strokeStyle = portColor(bit);
          ctx.beginPath();
          ctx.moveTo(0, 0);
          ctx.lineTo(tx, ty);
          ctx.stroke();
        }

        ctx.fillStyle = cycMask ? '#ff3030' : (surge > 0.35 ? '#ccffff' : (isPow ? '#00ffff' : '#94a3b8'));
        ctx.fillRect(-wIn / 2, -wIn / 2, wIn, wIn);

        if (isServer) {
          const s = Math.round(cellSize * (0.44 + surge * 0.08));
          ctx.fillStyle = '#0f172a';
          ctx.strokeStyle = '#00ffff';
          ctx.lineWidth = 1.6;
          ctx.fillRect(-s / 2, -s / 2, s, s);
          ctx.strokeRect(-s / 2, -s / 2, s, s);
        } else if (isPin) {
          const s = Math.round(cellSize * (0.40 + surge * 0.12));
          ctx.fillStyle = cycMask ? '#ff3030' : (surge > 0.4 ? '#ffffff' : (isPow ? '#00ffff' : '#1d4ed8'));
          ctx.strokeStyle = '#000000';
          ctx.lineWidth = 1.4;
          ctx.fillRect(-s / 2, -s / 2, s, s);
          ctx.strokeRect(-s / 2, -s / 2, s, s);
        }

        ctx.restore();
      }
    }

    // Outer border
    if (!wrap) {
      ctx.strokeStyle = '#000000';
      ctx.lineWidth = 5;
      ctx.strokeRect(pad - 2, pad - 2, boardPx + 4, boardPx + 4);
      ctx.strokeStyle = info.solved ? '#10b981' : '#d80000';
      ctx.lineWidth = 2.6;
      ctx.strokeRect(pad - 2, pad - 2, boardPx + 4, boardPx + 4);
    } else {
      ctx.save();
      ctx.strokeStyle = info.solved ? '#10b981' : '#64748b';
      ctx.lineWidth = 1.8;
      ctx.setLineDash([6, 4]);
      ctx.strokeRect(pad - 1, pad - 1, boardPx + 2, boardPx + 2);
      ctx.restore();
    }

    // Expanding shockwave ring + celebratory sparkle particles on win
    if (winAnim) {
      const pRing = Math.max(0, Math.min(1, winAnim.elapsed / 0.68));
      if (pRing > 0 && pRing < 1) {
        const sr = Math.floor(info.server / W);
        const sc = info.server % W;
        const ox = pad + (sc + 0.5) * cellSize;
        const oy = pad + (sr + 0.5) * cellSize;
        const radius = Math.max(0.5, pRing * boardPx * 0.85);
        ctx.save();
        ctx.strokeStyle = `rgba(16, 185, 129, ${((1 - pRing) * 0.75).toFixed(3)})`;
        ctx.lineWidth = Math.max(1.5, 5 * (1 - pRing));
        ctx.beginPath();
        ctx.arc(ox, oy, radius, 0, Math.PI * 2);
        ctx.stroke();
        ctx.restore();
      }

      for (const p of winAnim.particles) {
        if (p.life >= p.maxLife) continue;
        const alpha = 1 - p.life / p.maxLife;
        ctx.save();
        ctx.globalAlpha = Math.max(0, alpha);
        ctx.translate(p.x, p.y);
        ctx.rotate(p.rot);
        ctx.fillStyle = p.color;
        ctx.fillRect(-p.size / 2, -p.size / 2, p.size, p.size * 0.65);
        ctx.restore();
      }
    }
  }

  // Mouse interactions only (no keyboard control)
  canvas.addEventListener('contextmenu', (e) => e.preventDefault());

  canvas.addEventListener('mousedown', (e) => {
    const idx = screenToCell(e.clientX, e.clientY);
    if (idx === -1) return;
    if (e.button === 1 || e.shiftKey) {
      e.preventDefault();
      toggleLock(idx);
    } else if (e.button === 0) {
      rotateTile(idx, false); // Left-click: CCW
    } else if (e.button === 2) {
      rotateTile(idx, true);  // Right-click: CW
    }
  });

  canvas.addEventListener('mousemove', (e) => {
    const idx = screenToCell(e.clientX, e.clientY);
    if (idx !== hoverIdx) {
      hoverIdx = idx;
      drawBoard(analyzeBoard(grid, W, H, wrap));
    }
  });

  canvas.addEventListener('mouseleave', () => {
    if (hoverIdx !== -1) {
      hoverIdx = -1;
      drawBoard(analyzeBoard(grid, W, H, wrap));
    }
  });

  // Toolbar controls
  sizeBtns.forEach((btn) => {
    btn.addEventListener('click', () => {
      const sz = Number(btn.dataset.size);
      if (sz === W) return;
      W = H = sz;
      sizeBtns.forEach((b) => b.classList.toggle('active', b === btn));
      startPuzzle(false);
    });
  });

  btnWrap.addEventListener('click', () => {
    wrap = !wrap;
    btnWrap.setAttribute('aria-pressed', String(wrap));
    btnWrap.classList.toggle('active', wrap);
    btnWrap.textContent = wrap ? 'Wrap: On' : 'Wrap: Off';
    startPuzzle(false);
  });

  root.querySelector('[data-action="reset"]').addEventListener('click', () => {
    clearWinAnimation();
    grid = initialScramble.slice();
    locked = new Uint8Array(W * H);
    animAngles = new Float32Array(W * H);
    wasSolved = false;
    updateUIAndDraw();
  });

  root.querySelector('[data-action="solve"]').addEventListener('click', () => {
    grid = solution.slice();
    locked = new Uint8Array(W * H);
    animAngles = new Float32Array(W * H);
    updateUIAndDraw();
  });

  root.querySelector('[data-action="new"]').addEventListener('click', () => {
    startPuzzle(false);
  });

  window.addEventListener('resize', () => {
    resizeCanvas();
    drawBoard(analyzeBoard(grid, W, H, wrap));
  });

  startPuzzle(true);
})();
