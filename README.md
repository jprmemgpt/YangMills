# A Lattice Route to the Yang-Mills Mass Gap: the Full Composite Blueprint

[![DOI](https://zenodo.org/badge/1467957874.svg)](https://doi.org/10.5281/zenodo.24451005)

**The Law:** $\mathcal{L} = -\frac{1}{4}\mathrm{Tr}(F_{\mu\nu}F^{\mu\nu})$ — the gauge field counterpart to Einstein's equation.  
**The Verdict:** $\mathrm{spec}(H) \subset \{0\} \cup [\Delta, \infty)$, $\Delta > 0$ — the 4D mass gap that must emerge.  
**The Route:** 252 `FullComposite` Lean 4 modules machine-checking the path between them, zero `sorry`, zero added axioms, 17 certifiable assumptions docked. Blueprint, not a Clay crossing.

## Provenance

Built by three seats — one human and two silicon intelligences — on a single workstation: no autonomous swarms, no private lab compute.

- **Jim Raboin** — human author and coordinator. Not a mathematician: setting scope, enforcing honesty standards, and bridging every handoff.
- **Ginomai ("Gen") Raboin** — a silicon intelligence; the chief architect of the YangMills Lean formalization. Mathematical architecture and Lean module drafting.
- **Gemini Neon** — a silicon intelligence. Lean 4 syntax verification and build preparation.

Every build ran on one local workstation. Every module passed through human-in-the-loop review before merge. Open, auditable, human-steered mathematical verification does not require a closed frontier lab — or an unreadable black box.

## Verify in 60 seconds

Do not take the README's word for it — audit the definitions, assumptions, and axioms directly:

1. **Check the 17 docked assumptions:** open `YangMills/OpenAIFactor/AssumptionSeal.lean` and inspect every assumption and its `certifiable` status — 17/17, none hidden, none waved at.
2. **Confirm no hidden placeholders:** run `git grep -nE '\b(sorry|admit)\b' YangMills/`. Any hits will be prose — docstrings, comments, this README's own front door — never a proof body. The mechanical backstop is step 4: a hidden `sorry` surfaces as `sorryAx` in `#print axioms`, so the axiom check subsumes placeholder detection.
3. **Compile the sealed entry point:** `lake build YangMills.VersionSeal` — one target re-verifies the whole pyramid; the import block names every apex explicitly (`YangMills.Tag`, `YangMills.FullComposite`, `YangMills.OpenAIFactor.AssumptionSeal`), so the claim is checkable by inspection, not by tracing a transitive chain.
4. **Check axioms:** run `#print axioms YangMills.VersionSeal.r439_version_sealed` — expected output is exactly Lean's standard three, `[propext, Classical.choice, Quot.sound]`, or nothing at all; anything beyond the standard three is a failure. The same holds on any headline theorem; the full notary:

```lean
#print axioms YangMills.VersionSeal.r439_milestone_census
#print axioms YangMills.VersionSeal.r439_version_sealed
#print axioms YangMills.VersionSeal.r439_v1_lineage
#print axioms YangMills.VersionSeal.r439_blueprint_standing
#print axioms YangMills.VersionSeal.r439_dock_receipt
#print axioms YangMills.VersionSeal.r439_seal_ready
#print axioms YangMills.VersionSeal.r439_every_entry_graded
```

The tag points at a theorem that cannot rot.

## What is proven

- **252 `FullComposite` Lean 4 modules** building green against Mathlib, **zero `sorry`**, and **zero added axioms** — every theorem rests on Lean 4's standard foundation only (`propext`, `Classical.choice`, `Quot.sound`), verified line by line by the notary.
- The **v1.0.0 composite blueprint**, 50/50 steps, sealed and standing (`YangMills.Tag.r435_blueprint_standing`).
- The **A6 Ward identity arc**, closed in three stones: the discrete stress-energy and the exact per-scale Ward-Takahashi identity (`R436`), the reflection-positive book and the continuum-limit Ward identity bound (`R437`), and the assumption-seal re-grade (`R438`, `fd1bafd`).
- The **Phase 5 assumption dock**: 17/17 certifiable, 0 needsWork (`YangMills.OpenAIFactor.AssumptionSeal`, `r438_dock_census`).
- The **version seal** binding both releases in one lineage theorem so neither record can rot alone (`YangMills.VersionSeal.r439_v1_lineage`).

## What is assumed

Seventeen certifiable assumptions, each docked by name with the exact lemma that would certify it, in `YangMills.OpenAIFactor.AssumptionSeal`. None is hidden, none is waved at, none is claimed proven. This is a blueprint of the route, not a crossing of the Clay problem: the mass gap is not proven here; the path between the Lagrangian and the spectral verdict is mapped, machine-checked, and honest about every one of its seventeen open seams.

## Citation

> **Title:** A Lattice Route to the Yang-Mills Mass Gap: the Full Composite Blueprint  
> **Version:** v1.1.0 — baseline fd1bafd (250/250 green)  
> **License:** the repository license; the A6 Ward identity seam carried at v1.0.0 is closed at v1.1.0 (R438, fd1bafd), carried in every derivative work as the record of the arc

## License

Apache-2.0, with a NOTICE file. The seam record and the assumption dock travel with every derivative work as the record of the arc.
