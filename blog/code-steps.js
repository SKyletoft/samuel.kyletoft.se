(function () {
	const steps = document.querySelectorAll(".code-step");

	const isInteractive = (target) => {
		return target instanceof Element &&
			target.closest("button, a, input, label, select, summary, textarea");
	};

	const hasSelection = () => {
		const selection = window.getSelection();
		return selection && !selection.isCollapsed && selection.toString().length > 0;
	};

	steps.forEach((step) => {
		const button = step.querySelector(".code-step-toggle");
		const file = step.dataset.file;

		const setOpen = (open) => {
			step.classList.toggle("open", open);
			button.setAttribute("aria-expanded", String(open));
			button.textContent = open ? "Show additions only" : "Show full file";
			button.setAttribute(
				"aria-label",
				(open ? "Show additions only for " : "Show full file: ") + file
			);
		};

		button.addEventListener("click", (event) => {
			event.stopPropagation();
			setOpen(!step.classList.contains("open"));
		});

		step.addEventListener("click", (event) => {
			if (isInteractive(event.target) || hasSelection()) {
				return;
			}
			setOpen(!step.classList.contains("open"));
		});
	});
})();
