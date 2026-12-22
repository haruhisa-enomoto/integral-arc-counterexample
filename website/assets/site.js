const contents = document.querySelector(".proof-contents details")
if (contents) {
  const narrow = matchMedia("(max-width: 960px)")
  contents.open = !narrow.matches
  narrow.addEventListener("change", () => { contents.open = !narrow.matches })
  const links = [...contents.querySelectorAll('a[href^="#"]')]
  const sections = links.map(link => document.getElementById(link.hash.slice(1)))
  const markSection = () => {
    const at = sections.findLastIndex(section => section.getBoundingClientRect().top <= 55)
    links.forEach((link, i) => {
      if (i === at) link.setAttribute("aria-current", "location")
      else link.removeAttribute("aria-current")
    })
  }
  markSection()
  addEventListener("scroll", markSection, { passive: true })
}

const box = document.getElementById("filter")
if (box) {
  const rows = Array.from(document.querySelectorAll("[data-module]"))
  const groups = document.querySelectorAll("#modules section")
  const update = () => {
    const words = box.value.trim().toLowerCase().split(/\s+/)
    let total = 0
    for (const row of rows) {
      row.hidden = !words.every(w => row.dataset.module.includes(w))
      if (!row.hidden) total++
    }
    for (const group of groups) group.hidden = !group.querySelector("li:not([hidden])")
    document.getElementById("count").textContent = total + (total === 1 ? " module" : " modules")
  }
  box.addEventListener("input", update)
  update()
}
