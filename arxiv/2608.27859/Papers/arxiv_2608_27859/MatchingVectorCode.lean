module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhant Saraogi, "Improved Subexponential
   Upper Bounds for $3$-Restricted Matching Vector Families", arXiv:2608.27859 (v1),
   https://arxiv.org/abs/2608.27859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27859.Defs

/-!
# $3$-Query Matching Vector Codes and Local Decoding

This module recalls Yekhanin's matching vector code construction (`intro.tex` line 58) and
the $3$-query matching vector code structure used in Corollary 4 (`cor:mvc-lower`, `intro.tex`
lines 96–105) of Sidhant Saraogi, *"Improved Subexponential Upper Bounds for $3$-Restricted
Matching Vector Families"* (`arXiv:2608.27859v1`) from
`PaperLib.InformationTheory.Coding.MatchingVectorCode`:

- **Matching vector code encoding (`mvCodeEncode`)**: maps $x \in A^K$ to
  $C_{u,\zeta}(x)(e^{-1}(z)) = \sum_{j \in [K]} x(j) \zeta^{\langle u_j, z \rangle}$.
- **Structure `ThreeQueryMVCode`**: bundles a $3$-restricted matching vector family
  $(\mathcal{U}, \mathcal{V})$ in $\mathbb{Z}_m^n$, a primitive $m$-th root of unity $\zeta \in A$,
  and a coordinate indexing $e : \mathrm{Fin}\ N \simeq \mathbb{Z}_m^n$ with $N = m^n$.
- **Local decodability (`threeQueryMVCode_isLocallyDecodableCode`,
  `threeQueryMVCode_isLocallyDecodableCode_quarter`)**: every `ThreeQueryMVCode` is
  $(3, \delta, 3\delta)$-locally decodable (and in particular $(3, 1/12, 1/4)$-locally decodable)
  universally across coin universes.
- **Finite-field realization (`exists_threeQueryMVCode_of_isRestrictedMVF`)**: every
  $3$-restricted MVF modulo $m \ge 1$ yields a `ThreeQueryMVCode` over a prime field $\mathbb{F}_p$.
-/

namespace Papers.arxiv_2608_27859

public section

/-- **Matching vector code encoding (`intro.tex` line 58)**: maps $x \in A^K$ to
$C_{u,\zeta}(x)(\mathrm{idx}) = \sum_j x(j) \zeta^{\langle u_j, e(\mathrm{idx}) \rangle}$. -/
abbrev mvCodeEncode.{u} := @InformationTheory.mvCodeEncode.{u}

/-- **$3$-query matching vector code (`intro.tex` lines 58, 96–105)** constructed from a
$3$-restricted matching vector family in $\mathbb{Z}_m^n$ over a field with a primitive $m$-th
root of unity. -/
abbrev ThreeQueryMVCode.{u} := @InformationTheory.ThreeQueryMVCode.{u}

/-- **Local decodability of $3$-query matching vector codes (`intro.tex` line 58, `def:ldc`)**:
Every `ThreeQueryMVCode` obtained from a $3$-restricted matching vector family in $\mathbb{Z}_m^n$
with $m \ge 1$ is $(3, \delta, 3\delta)$-locally decodable for every $\delta \ge 0$. -/
theorem threeQueryMVCode_isLocallyDecodableCode.{v, u} {m n K N : ℕ} [NeZero m]
    {A : Type u} [Field A] [DecidableEq A]
    (M : ThreeQueryMVCode m n K N A) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsLocallyDecodableCode.{v, u} 3 δ (3 * δ) M.encode :=
  InformationTheory.ThreeQueryMVCode.isLocallyDecodableCode M hδ

/-- Every `ThreeQueryMVCode` over a field with a primitive $m$-th root of unity ($m \ge 1$) is
$(3, 1/12, 1/4)$-locally decodable. -/
theorem threeQueryMVCode_isLocallyDecodableCode_quarter.{v, u} {m n K N : ℕ} [NeZero m]
    {A : Type u} [Field A] [DecidableEq A] (M : ThreeQueryMVCode m n K N A) :
    IsLocallyDecodableCode.{v, u} 3 (1 / 12) (1 / 4) M.encode :=
  InformationTheory.ThreeQueryMVCode.isLocallyDecodableCode_quarter M

/-- Every $3$-restricted matching vector family $(u, v)$ in $\mathbb{Z}_m^n$ ($m \ge 1$) can be
realized as a $3$-query matching vector code of codeword length $m^n$ over a finite prime field
$\mathbb{F}_p$. -/
theorem exists_threeQueryMVCode_of_isRestrictedMVF {m n K : ℕ} [NeZero m]
    {u v : Fin K → Fin n → ZMod m} (h3 : IsRestrictedMVF 3 u v) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (M : ThreeQueryMVCode m n K (m ^ n) (ZMod p)),
      M.u = u ∧ M.v = v :=
  InformationTheory.exists_threeQueryMVCode_of_isRestrictedMVF h3

end

end Papers.arxiv_2608_27859
