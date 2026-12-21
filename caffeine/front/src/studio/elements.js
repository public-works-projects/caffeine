export function node(tag, text, cls) {
    const element = document.createElement(tag);
    if (text !== undefined) element.textContent = text;
    if (cls) element.className = cls;
    return element;
}

export function button(text, action, disabled = false) {
    const result = node("button", text);
    result.type = "button";
    result.disabled = disabled;
    result.addEventListener("click", action);
    return result;
}

export function selector(items, value, label, onChange) {
    const select = node("select");
    select.setAttribute("aria-label", label);
    items.forEach((text, i) => {
        const option = node("option", text);
        option.value = i;
        select.append(option);
    });
    select.value = value;
    select.addEventListener("change", () => onChange(Number(select.value)));
    return select;
}
