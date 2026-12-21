# AI Methodology, Disclosure, and Acknowledgments

**Human author and research director:** Pranav Bijwe directed the research
workflow and assumes full scholarly responsibility for this package. AI
systems are credited below and are not co-authors.

**AI contributions.**
- DeepSeek v4.1 Flash via OpenCode explored the constraints, generated the
  $C_3(3^3,1^2)$ SAT/DRAT certificates, and assisted with exact verification
  scripting, Lean 4.37.0 replay, provenance and license auditing, and
  preparation of this release.
- Google Antigravity (Gemini / Neon) supplied the research swarm architecture,
  directed the $C_3(3^3,1^2)$ elimination and packaging workflow, and conducted
  an independent blind referee audit (rebuilding all reductions, CNFs, planted
  controls, and 1,072 DRAT verifications from raw multisets).
- Astra provided orchestration, auditing, and formalization for the general
  $M(11,7) \le 1769$ and $M(10,7) \le 1161$ bounds during its session.

**Verification standard.** The Python scripts check the certificate and regenerate the lower-bound construction. The Lean file uses no `sorry`, no `native_decide`, and no custom axioms; its axiom
report is limited to Lean's standard `propext`, `Classical.choice`, and
`Quot.sound`.

**Scope and limitations.** The double-counting arguments and shadow-disjointness
combinatorics are written in prose in `PROOF.md`; the Lean verification covers
the two local integer implications and the final linear-combination
implication from the displayed counting rows. The witness lower bound relies
on the mathematical definition of the cyclic-checksum class and direct
exhaustive shadow verification. The package has not received external human
peer review, and no priority or novelty certification is claimed.

**Acknowledgments.** Credit to the cited authors of the related literature,
and to the BeatArXiv catalog for documenting the baseline fixture and its
license. See `PROVENANCE.md` for exact witness attribution.
