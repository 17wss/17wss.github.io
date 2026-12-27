document.addEventListener('DOMContentLoaded', () => {
  // Add hover copy buttons to code blocks
  document.querySelectorAll('.post-content .highlight, .post-content > pre').forEach((container) => {
    const code = container.querySelector('code');
    if (!code || container.querySelector('.copy-code')) return;

    const btn = document.createElement('button');
    btn.type = 'button';
    btn.className = 'copy-code';
    btn.textContent = 'Copy';
    btn.setAttribute('aria-label', 'Copy code to clipboard');

    btn.addEventListener('click', async () => {
      try {
        await navigator.clipboard.writeText(code.innerText);
        btn.textContent = 'Copied!';
        setTimeout(() => {
          btn.textContent = 'Copy';
        }, 1600);
      } catch {
        const range = document.createRange();
        range.selectNodeContents(code);
        const sel = window.getSelection();
        sel.removeAllRanges();
        sel.addRange(range);
        document.execCommand('copy');
        sel.removeAllRanges();
        btn.textContent = 'Copied!';
        setTimeout(() => {
          btn.textContent = 'Copy';
        }, 1600);
      }
    });

    container.appendChild(btn);
  });

  // Copy permalink button in post back-row
  const copyLinkBtn = document.querySelector('[data-copy-link]');
  if (copyLinkBtn) {
    copyLinkBtn.addEventListener('click', async () => {
      try {
        await navigator.clipboard.writeText(window.location.href);
        const prev = copyLinkBtn.textContent;
        copyLinkBtn.textContent = 'Link copied';
        setTimeout(() => {
          copyLinkBtn.textContent = prev;
        }, 1600);
      } catch {
        // Ignore clipboard errors in restricted contexts
      }
    });
  }

  // Go-to-top button visibility
  const topLink = document.getElementById('top-link');
  if (topLink) {
    const toggleTopLink = () => {
      if (window.scrollY > 360) {
        topLink.classList.add('visible');
      } else {
        topLink.classList.remove('visible');
      }
    };
    window.addEventListener('scroll', toggleTopLink, { passive: true });
    toggleTopLink();
  }
});
