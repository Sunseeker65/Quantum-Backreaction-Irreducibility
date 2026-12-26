# Quantum Backreaction Irreducibility (QBI)

**The Irreducibility of Quantum Backreaction**

*When Does the Geometry of a Universe Admit a Finite-Dimensional Description?*

Research initiated by Stephan U. Breu.

## Objective
Investigate exact finite-dimensional closure of semiclassical cosmological dynamics, including interacting quantum matter, at fixed physical parameters. The project is not restricted to a lemniscatic or periodic cosmology. Exact representation and approximation are distinct questions.

## Status
Infrastructure only. No new physical theorem is claimed. Independent mathematical investigations precede formalization.

## Verification
Lean 4 and Mathlib v4.36.0. The workflow dynamically reads fully qualified `#print axioms` registrations from QBI.lean. GREEN requires successful Lean execution, complete unique reports, no warnings or errors, and only standard permitted axioms (propext, Classical.choice, Quot.sound). The audit covers registered declarations; register every research theorem. Update QBI.lean for subsequent research packages. The first CI run resolves the Lake manifest; download the dependency artifact and commit the manifest to pin transitive dependencies.

## License
Apache-2.0.
