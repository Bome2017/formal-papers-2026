module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Y. Chapovskyi and A. Petravchuk, "A family of maximal subalgebras of the Lie algebra $W_n(K)$",
arXiv:2602.19601 (arXiv:2602.19601v1), https://arxiv.org/abs/2602.19601v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Order.Atoms
public import Papers.arxiv_2602_19601.MaximalSubalgebras
public import Papers.arxiv_2602_19601.WittRank

import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Polynomial Maximal Subalgebras of $W_n(K)$

This module formalizes Section 3 of `arXiv:2602.19601v1` under standard Lean axioms. Given an
ideal $I \trianglelefteq P_n = K[x_1, \dots, x_n]$ and a Lie subalgebra $L \le W_n(K)$, we
construct the product Lie subalgebra $I L$, prove that $I L$ is a polynomial subalgebra with
$\mathrm{rk}(I L) = \mathrm{rk}(L)$ when $I \ne 0$, establish finite $P_n$-generation of
polynomial subalgebras, and prove both parts of the structure theorem (`th:poly`) for maximal
subalgebras $M \le W_n(K)$ of rank $n$. We also verify joint non-vacuity of both branches on
intended-domain infinite-dimensional examples ($m_s(K) \le W_n(K)$ and
$\{D \in W_n(K) \mid x_1 \mid D(x_1)\}$) and provide compiling counterexamples documenting the
source statement and proof-calculation discrepancies recorded in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2602_19601.idealMulLieSubalgebra`: the Lie subalgebra $I L \le W_n(K)$ spanned
  over $K$ by $\{f D \mid f \in I,\, D \in L\}$.
- `Papers.arxiv_2602_19601.isPolynomialSubalgebra_idealMulLieSubalgebra`,
  `Papers.arxiv_2602_19601.le_top_idealMulLieSubalgebra`,
  `Papers.arxiv_2602_19601.subsetRank_idealMulLieSubalgebra`,
  `Papers.arxiv_2602_19601.exists_fin_generators_of_isPolynomialSubalgebra`: basic properties of
  $I L$ and finite $P_n$-generation of polynomial subalgebras.
- `Papers.arxiv_2602_19601.maxPolyIdeal`, `Papers.arxiv_2602_19601.quotToWittQuot`,
  `Papers.arxiv_2602_19601.quotientIdealRank`: maximal polynomial ideal $M_0 \trianglelefteq M$
  and quotient ideal rank in $M / M_0$.
- `Papers.arxiv_2602_19601.maximal_nonpoly_unique_max_poly_ideal`,
  `Papers.arxiv_2602_19601.exists_ideal_mul_witt_le_of_isPolynomialSubalgebra`,
  `Papers.arxiv_2602_19601.maximal_rank_eq_poly_or_nonpoly`: structure of maximal non-polynomial
  and polynomial subalgebras of rank $n$ (`th:poly`).
- `Papers.arxiv_2602_19601.firstVarVanishSubalgebra`,
  `Papers.arxiv_2602_19601.isCoatom_firstVarVanishSubalgebra`,
  `Papers.arxiv_2602_19601.maxSubalgebra_nonpoly_witness`: intended-domain non-vacuity witnesses
  for both branches of `th:poly`.
- `Papers.arxiv_2602_19601.errata_th_poly_part1_zero_ideal_counterexample`,
  `Papers.arxiv_2602_19601.errata_th_poly_part1_unrepaired_false`,
  `Papers.arxiv_2602_19601.errata_th_1_part1_bracket_counterexample`: compiling counterexamples
  for `README.md#formalization-notes`.

## Source correspondence

- Section 3 preliminaries (`arXiv:2602.19601v1`): `idealMulLieSubalgebra`,
  `isPolynomialSubalgebra_idealMulLieSubalgebra`, `le_top_idealMulLieSubalgebra`,
  `subsetRank_idealMulLieSubalgebra`, `exists_fin_generators_of_isPolynomialSubalgebra`.
- `th:poly` (1)–(2) (`arXiv:2602.19601v1`): `maximal_nonpoly_unique_max_poly_ideal`,
  `exists_ideal_mul_witt_le_of_isPolynomialSubalgebra`, `maximal_rank_eq_poly_or_nonpoly`.

## Formalization Notes

- In the statement of `th:poly` (1) (`arXiv:2602.19601v1`), the conclusion reads "$M/M_0$ does not
  contain any ideals of rank $< n - k$", omitting the word "nonzero". Since $k < n$, the zero
  ideal $\bot$ of $M / M_0$ always has rank $0 < n - k$ (`quotientIdealRank_bot_lt_sub`,
  `errata_th_poly_part1_zero_ideal_counterexample`, and `errata_th_poly_part1_unrepaired_false`
  on $M = m_1(K) \le W_2(K)$); the authors' proof
  in the source explicitly restricts to nonzero ideals of $M / M_0$, which is how the conclusion
  is formalized here (`Q ≠ ⊥`).
-/

public section

namespace Papers.arxiv_2602_19601

open MvPolynomial

section IdealMulLieSubalgebra

variable {K : Type*} [CommRing K] {n : ℕ}

private lemma poly_smul_k_smul_comm (p : Poly K n) (c : K) (D : Witt K n) :
    p • (c • D) = c • (p • D) := by
  apply Derivation.ext
  intro g
  simp only [smul_apply, smul_eq_mul, Algebra.smul_def]
  ring

private lemma witt_lie_zero (x : Witt K n) : ⁅x, (0 : Witt K n)⁆ = 0 := by
  apply Derivation.ext; intro g
  rw [Derivation.commutator_apply, zero_apply, map_zero, zero_apply, sub_self]

private lemma witt_zero_lie (x : Witt K n) : ⁅(0 : Witt K n), x⁆ = 0 := by
  rw [← lie_skew, witt_lie_zero, neg_zero]

private lemma witt_lie_add (x y z : Witt K n) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ :=
  LieRing.lie_add x y z

private lemma witt_add_lie (x y z : Witt K n) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ :=
  LieRing.add_lie x y z

private lemma witt_lie_smul (c : K) (x y : Witt K n) : ⁅x, c • y⁆ = c • ⁅x, y⁆ :=
  LieAlgebra.lie_smul c x y

private lemma witt_smul_lie (c : K) (x y : Witt K n) : ⁅c • x, y⁆ = c • ⁅x, y⁆ := by
  rw [← lie_skew (c • x) y, witt_lie_smul, ← smul_neg c ⁅y, x⁆, lie_skew]

private lemma span_k_eq_idealMulSubmodule (I : Ideal (Poly K n))
    (L : LieSubalgebra K (Witt K n)) :
    Submodule.span K {x : Witt K n | ∃ f ∈ I, ∃ D ∈ L, f • D = x} =
      (idealMulSubmodule I (L : Set (Witt K n))).restrictScalars K := by
  let G : Set (Witt K n) := {x : Witt K n | ∃ f ∈ I, ∃ D ∈ L, f • D = x}
  let V : Submodule K (Witt K n) := Submodule.span K G
  have hsmul : ∀ (p : Poly K n) {x : Witt K n}, x ∈ V → p • x ∈ V := by
    intro p x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨f, hf, D, hD, rfl⟩ := hy
      exact Submodule.subset_span ⟨p * f, I.mul_mem_left p hf, D, hD, mul_smul p f D⟩
    | zero => rw [smul_zero]; exact V.zero_mem
    | add _ _ _ _ hy hz => rw [smul_add]; exact V.add_mem hy hz
    | smul c _ _ hy => rw [poly_smul_k_smul_comm]; exact V.smul_mem c hy
  let VP : Submodule (Poly K n) (Witt K n) :=
    { carrier := V
      add_mem' := V.add_mem
      zero_mem' := V.zero_mem
      smul_mem' := fun p _ hx => hsmul p hx }
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨f, hf, D, hD, rfl⟩
    exact smul_mem_idealMulSubmodule hf hD
  · intro x hx
    change x ∈ idealMulSubmodule I (L : Set (Witt K n)) at hx
    rw [idealMulSubmodule_eq_span] at hx
    have hle : Submodule.span (Poly K n) G ≤ VP :=
      Submodule.span_le.mpr fun y hy => Submodule.subset_span hy
    exact hle hx

/-- For an ideal $I \trianglelefteq P_n$ and a Lie subalgebra $L \le W_n(K)$, the product $I L$
is the Lie subalgebra of $W_n(K)$ spanned over $K$ by $\{f D \mid f \in I,\, D \in L\}$. -/
noncomputable def idealMulLieSubalgebra (I : Ideal (Poly K n))
    (L : LieSubalgebra K (Witt K n)) : LieSubalgebra K (Witt K n) :=
  { Submodule.span K {x : Witt K n | ∃ f ∈ I, ∃ D ∈ L, f • D = x} with
    lie_mem' := by
      intro x y hx hy
      let G : Set (Witt K n) := {z : Witt K n | ∃ f ∈ I, ∃ D ∈ L, f • D = z}
      let V : Submodule K (Witt K n) := Submodule.span K G
      change ⁅x, y⁆ ∈ V
      induction hx using Submodule.span_induction with
      | mem x₀ hx₀ =>
        obtain ⟨f, hf, D₁, hD₁, rfl⟩ := hx₀
        induction hy using Submodule.span_induction with
        | mem y₀ hy₀ =>
          obtain ⟨g, hg, D₂, hD₂, rfl⟩ := hy₀
          rw [bracket_smul_smul]
          have h1 : (f * D₁ g) • D₂ ∈ V :=
            Submodule.subset_span ⟨f * D₁ g, I.mul_mem_right (D₁ g) hf, D₂, hD₂, rfl⟩
          have h2 : (g * D₂ f) • D₁ ∈ V :=
            Submodule.subset_span ⟨g * D₂ f, I.mul_mem_right (D₂ f) hg, D₁, hD₁, rfl⟩
          have h3 : (f * g) • ⁅D₁, D₂⁆ ∈ V :=
            Submodule.subset_span ⟨f * g, I.mul_mem_right g hf, ⁅D₁, D₂⁆, L.lie_mem hD₁ hD₂, rfl⟩
          exact V.add_mem (V.sub_mem h1 h2) h3
        | zero => rw [witt_lie_zero]; exact V.zero_mem
        | add _ _ _ _ ih₁ ih₂ => rw [witt_lie_add]; exact V.add_mem ih₁ ih₂
        | smul c _ _ ih => rw [witt_lie_smul]; exact V.smul_mem c ih
      | zero => rw [witt_zero_lie]; exact V.zero_mem
      | add _ _ _ _ ih₁ ih₂ => rw [witt_add_lie]; exact V.add_mem ih₁ ih₂
      | smul c _ _ ih => rw [witt_smul_lie]; exact V.smul_mem c ih }

/-- Membership in `idealMulLieSubalgebra I L` coincides with membership in
`idealMulSubmodule I (L : Set (Witt K n))`. -/
@[simp]
theorem mem_idealMulLieSubalgebra_iff {I : Ideal (Poly K n)} {L : LieSubalgebra K (Witt K n)}
    {x : Witt K n} :
    x ∈ idealMulLieSubalgebra I L ↔ x ∈ idealMulSubmodule I (L : Set (Witt K n)) := by
  change x ∈ Submodule.span K {z : Witt K n | ∃ f ∈ I, ∃ D ∈ L, f • D = z} ↔ _
  rw [span_k_eq_idealMulSubmodule]
  rfl

/-- The underlying set of `idealMulLieSubalgebra I L` equals `idealMulSubmodule I L`. -/
theorem coe_idealMulLieSubalgebra_eq_idealMulSubmodule (I : Ideal (Poly K n))
    (L : LieSubalgebra K (Witt K n)) :
    (idealMulLieSubalgebra I L : Set (Witt K n)) = idealMulSubmodule I (L : Set (Witt K n)) := by
  ext x
  exact mem_idealMulLieSubalgebra_iff

/-- Any product `f • D` with `f ∈ I` and `D ∈ L` belongs to `idealMulLieSubalgebra I L`. -/
theorem smul_mem_idealMulLieSubalgebra {I : Ideal (Poly K n)} {L : LieSubalgebra K (Witt K n)}
    {f : Poly K n} {D : Witt K n} (hf : f ∈ I) (hD : D ∈ L) :
    f • D ∈ idealMulLieSubalgebra I L := by
  rw [mem_idealMulLieSubalgebra_iff]
  exact smul_mem_idealMulSubmodule hf hD

/-- For every ideal $I \trianglelefteq P_n$ and Lie subalgebra $L \le W_n(K)$, $I L$ is a
polynomial subalgebra of $W_n(K)$. -/
theorem isPolynomialSubalgebra_idealMulLieSubalgebra (I : Ideal (Poly K n))
    (L : LieSubalgebra K (Witt K n)) :
    IsPolynomialSubalgebra (idealMulLieSubalgebra I L) := by
  rw [isPolynomialSubalgebra_iff]
  intro f D hD
  rw [mem_idealMulLieSubalgebra_iff] at hD ⊢
  exact (idealMulSubmodule I (L : Set (Witt K n))).smul_mem f hD

/-- Every Lie subalgebra $L \le W_n(K)$ is contained in $P_n L = \top \cdot L$. -/
theorem le_top_idealMulLieSubalgebra (L : LieSubalgebra K (Witt K n)) :
    L ≤ idealMulLieSubalgebra ⊤ L := by
  intro D hD
  have h1 : (1 : Poly K n) • D ∈ idealMulLieSubalgebra ⊤ L :=
    smul_mem_idealMulLieSubalgebra Submodule.mem_top hD
  rwa [one_smul] at h1

/-- For any nonzero ideal $I \trianglelefteq P_n$ over an integral domain $K$ and any Lie
subalgebra $L \le W_n(K)$, $\mathrm{rk}(I L) = \mathrm{rk}(L)$. -/
theorem subsetRank_idealMulLieSubalgebra [IsDomain K] {I : Ideal (Poly K n)} (hI : I ≠ ⊥)
    (L : LieSubalgebra K (Witt K n)) :
    subsetRank (K := K) n (idealMulLieSubalgebra I L : Set (Witt K n)) =
      subsetRank (K := K) n (L : Set (Witt K n)) := by
  rw [coe_idealMulLieSubalgebra_eq_idealMulSubmodule, subsetRank_def, Submodule.span_eq]
  exact moduleRank_idealMulSubmodule hI (L : Set (Witt K n))

/-- Every polynomial subalgebra $L \le W_n(K)$ over a Noetherian ring $K$ admits finitely many
elements $D_1, \dots, D_m \in L$ such that $L = P_n D_1 + \dots + P_n D_m$. -/
theorem exists_fin_generators_of_isPolynomialSubalgebra [IsNoetherianRing K]
    (L : LieSubalgebra K (Witt K n)) (hL : IsPolynomialSubalgebra L) :
    ∃ (m : ℕ) (D : Fin m → Witt K n),
      (∀ i, D i ∈ L) ∧ ∀ x : Witt K n, x ∈ L ↔ ∃ f : Fin m → Poly K n, x = ∑ i, f i • D i := by
  obtain ⟨s, hs⟩ := fg_of_isPolynomialSubalgebra L hL
  let e : Fin s.card ≃ ↥s := s.equivFin.symm
  let D : Fin s.card → Witt K n := fun i => (e i).1
  have hrange : Set.range D = (s : Set (Witt K n)) := by
    ext x
    simp only [Set.mem_range, D]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  refine ⟨s.card, D, fun i => ?_, fun x => ?_⟩
  · rw [← mem_polySubmodule L hL, ← hs]
    exact Submodule.subset_span (e i).2
  · rw [← mem_polySubmodule L hL, ← hs, ← hrange, Submodule.mem_span_range_iff_exists_fun]
    exact ⟨fun ⟨f, hf⟩ => ⟨f, hf.symm⟩, fun ⟨f, hf⟩ => ⟨f, hf.symm⟩⟩

end IdealMulLieSubalgebra

section MaxPolyIdealAndQuotientRank

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The unique maximal (largest) polynomial Lie ideal of a Lie subalgebra $M \le W_n(K)$,
defined as the supremum of all polynomial ideals of $M$. -/
noncomputable def maxPolyIdeal (M : LieSubalgebra K (Witt K n)) : LieIdeal K M :=
  sSup {I : LieIdeal K M | IsPolynomialIdeal I}

/-- Definitional unfolding of `maxPolyIdeal`. -/
theorem maxPolyIdeal_def (M : LieSubalgebra K (Witt K n)) :
    maxPolyIdeal M = sSup {I : LieIdeal K M | IsPolynomialIdeal I} := by
  rw [maxPolyIdeal]

/-- `maxPolyIdeal M` is itself a polynomial ideal of `M`. -/
theorem isPolynomialIdeal_maxPolyIdeal (M : LieSubalgebra K (Witt K n)) :
    IsPolynomialIdeal (maxPolyIdeal M) :=
  isPolynomialIdeal_sSup fun _ hI => hI

/-- Every polynomial ideal of `M` is contained in `maxPolyIdeal M`. -/
theorem le_maxPolyIdeal_of_isPolynomialIdeal {M : LieSubalgebra K (Witt K n)}
    {I : LieIdeal K M} (hI : IsPolynomialIdeal I) :
    I ≤ maxPolyIdeal M :=
  le_sSup hI

/-- Any polynomial ideal of `M` that is maximal by inclusion among polynomial ideals of `M`
equals `maxPolyIdeal M`. -/
theorem eq_maxPolyIdeal_of_maximal {M : LieSubalgebra K (Witt K n)} {M₀ : LieIdeal K M}
    (hM₀ : IsPolynomialIdeal M₀)
    (hmax : ∀ I : LieIdeal K M, IsPolynomialIdeal I → M₀ ≤ I → I = M₀) :
    M₀ = maxPolyIdeal M :=
  (hmax (maxPolyIdeal M) (isPolynomialIdeal_maxPolyIdeal M)
    (le_maxPolyIdeal_of_isPolynomialIdeal hM₀)).symm

/-- Canonical injective $K$-linear embedding of the Lie quotient $M / M_0$ into the $P_n$-module
quotient $W_n(K) / M_0$ when $M_0$ is a polynomial ideal of $M$. -/
noncomputable def quotToWittQuot {M : LieSubalgebra K (Witt K n)} {M₀ : LieIdeal K M}
    (hM₀ : IsPolynomialIdeal M₀) :
    (M ⧸ M₀) →ₗ[K] (Witt K n ⧸ idealPolySubmodule M₀ hM₀) :=
  M₀.toSubmodule.liftQ
    (((idealPolySubmodule M₀ hM₀).mkQ.restrictScalars K).comp M.toSubmodule.subtype)
    (by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearMap.restrictScalars_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        coe_mem_idealPolySubmodule_iff hM₀]
      exact hx)

/-- `quotToWittQuot` sends the Lie quotient class of $x \in M$ to the module quotient class of
$(x : W_n(K))$ modulo `idealPolySubmodule M₀ hM₀`. -/
@[simp]
theorem quotToWittQuot_mk {M : LieSubalgebra K (Witt K n)} {M₀ : LieIdeal K M}
    (hM₀ : IsPolynomialIdeal M₀) (x : M) :
    quotToWittQuot hM₀ (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (p := idealPolySubmodule M₀ hM₀) (x : Witt K n) := by
  rw [quotToWittQuot]
  rfl

/-- `quotToWittQuot` composed with `M₀.mkQ` sends $x \in M$ to its class modulo
`idealPolySubmodule M₀ hM₀`. -/
theorem quotToWittQuot_mkQ {M : LieSubalgebra K (Witt K n)} {M₀ : LieIdeal K M}
    (hM₀ : IsPolynomialIdeal M₀) (x : M) :
    quotToWittQuot hM₀ (M₀.mkQ x) =
      Submodule.Quotient.mk (p := idealPolySubmodule M₀ hM₀) (x : Witt K n) :=
  quotToWittQuot_mk hM₀ x

/-- `quotToWittQuot hM₀` is injective. -/
theorem quotToWittQuot_injective {M : LieSubalgebra K (Witt K n)} {M₀ : LieIdeal K M}
    (hM₀ : IsPolynomialIdeal M₀) :
    Function.Injective (quotToWittQuot hM₀) := by
  rw [← LinearMap.ker_eq_bot, quotToWittQuot]
  refine Submodule.ker_liftQ_eq_bot _ _ _ fun x hx => ?_
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
    LinearMap.restrictScalars_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    coe_mem_idealPolySubmodule_iff hM₀] at hx
  exact hx

/-- The rank over $P_n$ of an ideal $Q \trianglelefteq M / M_0$ (for a polynomial ideal
$M_0 \trianglelefteq M$), defined as the $P_n$-subset rank of its image in the $P_n$-module
$W_n(K) / M_0$. -/
noncomputable def quotientIdealRank {M : LieSubalgebra K (Witt K n)} {M₀ : LieIdeal K M}
    (hM₀ : IsPolynomialIdeal M₀) (Q : LieIdeal K (M ⧸ M₀)) : ℕ :=
  subsetRank (K := K) n (quotToWittQuot hM₀ '' (Q : Set (M ⧸ M₀)))

/-- Definitional unfolding of `quotientIdealRank`. -/
theorem quotientIdealRank_def {M : LieSubalgebra K (Witt K n)} {M₀ : LieIdeal K M}
    (hM₀ : IsPolynomialIdeal M₀) (Q : LieIdeal K (M ⧸ M₀)) :
    quotientIdealRank hM₀ Q =
      subsetRank (K := K) n (quotToWittQuot hM₀ '' (Q : Set (M ⧸ M₀))) := by
  rw [quotientIdealRank]

/-- The zero ideal $\bot$ of $M / M_0$ has quotient rank $0$. -/
@[simp]
theorem quotientIdealRank_bot [Nontrivial K] {M : LieSubalgebra K (Witt K n)} {M₀ : LieIdeal K M}
    (hM₀ : IsPolynomialIdeal M₀) :
    quotientIdealRank hM₀ (⊥ : LieIdeal K (M ⧸ M₀)) = 0 := by
  have hbot : ((⊥ : LieIdeal K (M ⧸ M₀)) : Set (M ⧸ M₀)) = {0} := by
    ext q
    simp
  rw [quotientIdealRank_def, hbot, Set.image_singleton, map_zero, subsetRank_singleton_zero]

/-- For any polynomial ideal $M_0 \trianglelefteq M$ of rank $k < n$, the zero ideal $\bot$ of
$M / M_0$ has quotient rank $0 < n - k$. -/
theorem quotientIdealRank_bot_lt_sub [Nontrivial K] {M : LieSubalgebra K (Witt K n)}
    {M₀ : LieIdeal K M} (hM₀ : IsPolynomialIdeal M₀)
    (hk : moduleRank (K := K) n (idealPolySubmodule M₀ hM₀) < n) :
    quotientIdealRank hM₀ (⊥ : LieIdeal K (M ⧸ M₀)) <
      n - moduleRank (K := K) n (idealPolySubmodule M₀ hM₀) := by
  rw [quotientIdealRank_bot]
  omega

/-- Additivity of rank across the quotient $M \to M / M_0$: for any ideal
$Q \trianglelefteq M / M_0$ with preimage
$J = Q.\mathrm{comap}(M_0.\mathrm{mkQ}) \trianglelefteq M$,
$\mathrm{rk}(M_0) + \mathrm{rk}(Q) = \mathrm{rk}(J)$. -/
theorem moduleRank_add_quotientIdealRank [IsDomain K] {M : LieSubalgebra K (Witt K n)}
    {M₀ : LieIdeal K M} (hM₀ : IsPolynomialIdeal M₀) (Q : LieIdeal K (M ⧸ M₀)) :
    moduleRank (K := K) n (idealPolySubmodule M₀ hM₀) + quotientIdealRank hM₀ Q =
      subsetRank (K := K) n (Subtype.val '' ((Q.comap M₀.mkQ : LieIdeal K M) : Set M)) := by
  let J : LieIdeal K M := Q.comap M₀.mkQ
  have hM₀J : M₀ ≤ J := by
    intro x hx
    change M₀.mkQ x ∈ Q
    rw [(M₀.mkQ_eq_zero).mpr hx]
    exact Q.zero_mem
  have himg : quotToWittQuot hM₀ '' (Q : Set (M ⧸ M₀)) =
      Submodule.Quotient.mk (p := idealPolySubmodule M₀ hM₀) '' (Subtype.val '' (J : Set M)) := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨x, rfl⟩ := LieIdeal.surjective_mkQ M₀ q
      have hxJ : x ∈ J := hq
      exact ⟨(x : Witt K n), ⟨x, hxJ, rfl⟩, (quotToWittQuot_mkQ hM₀ x).symm⟩
    · rintro ⟨_, ⟨x, hxJ, rfl⟩, rfl⟩
      exact ⟨M₀.mkQ x, hxJ, quotToWittQuot_mkQ hM₀ x⟩
  have hspan : idealPolySubmodule M₀ hM₀ ≤
      Submodule.span (Poly K n) (Subtype.val '' (J : Set M)) := by
    rw [idealPolySubmodule_eq_span hM₀]
    exact Submodule.span_mono (Set.image_mono hM₀J)
  rw [quotientIdealRank_def, himg]
  exact subsetRank_quotient_eq (idealPolySubmodule M₀ hM₀) (Subtype.val '' (J : Set M)) hspan

end MaxPolyIdealAndQuotientRank

section MaximalRankStructure

/-- Any proper Lie subalgebra $M \ne \top$ of $W_n(K)$ forces $n \ge 1$. -/
lemma pos_of_ne_top_subalgebra {K : Type*} [CommRing K] {n : ℕ}
    {M : LieSubalgebra K (Witt K n)} (hM : M ≠ ⊤) : 0 < n := by
  by_contra hn
  have hn0 : n = 0 := by omega
  subst hn0
  exact hM (eq_top_iff.mpr fun D _ =>
    (MvPolynomial.derivation_ext fun i => i.elim0 : D = 0) ▸ M.zero_mem)

/-- Every polynomial subalgebra $M \le W_n(K)$ of rank $n$ over an integral domain $K$ contains
the rank-$n$ polynomial subalgebra $I W_n(K)$ for some nonzero ideal $I \trianglelefteq P_n$. -/
theorem exists_ideal_mul_witt_le_of_isPolynomialSubalgebra {K : Type*} [CommRing K] [IsDomain K]
    {n : ℕ} {M : LieSubalgebra K (Witt K n)} (hM_poly : IsPolynomialSubalgebra M)
    (hM_rk : subsetRank (K := K) n (M : Set (Witt K n)) = n) :
    ∃ I : Ideal (Poly K n), I ≠ ⊥ ∧
      idealMulLieSubalgebra I ⊤ ≤ M ∧
      subsetRank (K := K) n (idealMulLieSubalgebra I ⊤ : Set (Witt K n)) = n := by
  have hmod_rk : moduleRank (K := K) n (polySubmodule M hM_poly) = n := by
    have hspan : Submodule.span (Poly K n) (M : Set (Witt K n)) = polySubmodule M hM_poly := by
      rw [← coe_polySubmodule M hM_poly, Submodule.span_eq]
    rwa [subsetRank_def, hspan] at hM_rk
  let I : Ideal (Poly K n) :=
    { carrier := {f : Poly K n | ∀ D : Witt K n, f • D ∈ M}
      add_mem' := fun hf hg D => by rw [add_smul]; exact M.add_mem (hf D) (hg D)
      zero_mem' := fun D => by rw [zero_smul]; exact M.zero_mem
      smul_mem' := fun c f hf D => by
        rw [smul_eq_mul, mul_smul]
        exact (isPolynomialSubalgebra_iff M).mp hM_poly c (hf D) }
  have hI_ne_bot : I ≠ ⊥ := by
    obtain ⟨h, hh0, hh⟩ := exists_nonzero_smul_witt_le_of_moduleRank_eq hmod_rk
    intro hbot
    have hhI : h ∈ I := fun D => (mem_polySubmodule M hM_poly).mp (hh D)
    rw [hbot, Submodule.mem_bot] at hhI
    exact hh0 hhI
  have hIW_le : idealMulLieSubalgebra I ⊤ ≤ M := by
    intro x hx
    rw [mem_idealMulLieSubalgebra_iff] at hx
    have hle : idealMulSubmodule I ((⊤ : LieSubalgebra K (Witt K n)) : Set (Witt K n)) ≤
        polySubmodule M hM_poly :=
      idealMulSubmodule_le_of_smul_mem fun f hf D _ => (mem_polySubmodule M hM_poly).mpr (hf D)
    exact (mem_polySubmodule M hM_poly).mp (hle hx)
  have hIW_rk : subsetRank (K := K) n (idealMulLieSubalgebra I ⊤ : Set (Witt K n)) = n := by
    have htop_univ : ((⊤ : LieSubalgebra K (Witt K n)) : Set (Witt K n)) = Set.univ := rfl
    rw [subsetRank_idealMulLieSubalgebra hI_ne_bot ⊤, htop_univ, subsetRank_univ_witt]
  exact ⟨I, hI_ne_bot, hIW_le, hIW_rk⟩

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- Every Lie ideal $J \trianglelefteq M$ of a maximal subalgebra $M \le W_n(K)$ whose rank over
$P_n$ is strictly less than $n$ is contained in `maxPolyIdeal M`. -/
theorem le_maxPolyIdeal_of_subsetRank_lt {M : LieSubalgebra K (Witt K n)} (hM_max : IsCoatom M)
    {J : LieIdeal K M} (hJ_rk : subsetRank (K := K) n (Subtype.val '' (J : Set M)) < n) :
    J ≤ maxPolyIdeal M := by
  by_cases hJ0 : J = ⊥
  · exact hJ0 ▸ bot_le
  let Jsub : LieSubalgebra K (Witt K n) := J.toLieSubalgebra.map M.incl
  have hJsub_set : (Jsub : Set (Witt K n)) = Subtype.val '' (J : Set M) := by ext x; simp [Jsub]
  let PJ : LieSubalgebra K (Witt K n) := idealMulLieSubalgebra ⊤ Jsub
  have hM_norm : ∀ m ∈ M, ∀ x ∈ PJ, ⁅m, x⁆ ∈ PJ := by
    intro m hm x hx
    change x ∈ Submodule.span K
      {z : Witt K n | ∃ f ∈ (⊤ : Ideal (Poly K n)), ∃ D ∈ Jsub, f • D = z} at hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨f, _, D, hDJ, rfl⟩ := hz
      obtain ⟨y, hyJ, rfl⟩ : ∃ y ∈ J, (y : Witt K n) = D := by simpa [Jsub] using hDJ
      have hbr := bracket_smul_smul (1 : Poly K n) f m (y : Witt K n)
      rw [one_smul, one_mul, one_mul, Derivation.map_one_eq_zero, mul_zero, zero_smul, sub_zero]
        at hbr
      rw [hbr]
      have h1 : m f • (y : Witt K n) ∈ PJ := smul_mem_idealMulLieSubalgebra Submodule.mem_top hDJ
      have hmy_sub : ⁅m, (y : Witt K n)⁆ ∈ Jsub :=
        (LieSubalgebra.mem_map M.incl J.toLieSubalgebra _).mpr
          ⟨⁅(⟨m, hm⟩ : M), y⁆, J.lie_mem hyJ, rfl⟩
      exact PJ.add_mem h1 (smul_mem_idealMulLieSubalgebra Submodule.mem_top hmy_sub)
    | zero => rw [witt_lie_zero]; exact PJ.zero_mem
    | add _ _ _ _ ih₁ ih₂ => rw [witt_lie_add]; exact PJ.add_mem ih₁ ih₂
    | smul c _ _ ih => rw [witt_lie_smul]; exact PJ.smul_mem c ih
  let M₁ : LieSubalgebra K (Witt K n) :=
    { M.toSubmodule ⊔ PJ.toSubmodule with
      lie_mem' := by
        intro u v hu hv
        change u ∈ M.toSubmodule ⊔ PJ.toSubmodule at hu
        change v ∈ M.toSubmodule ⊔ PJ.toSubmodule at hv
        change ⁅u, v⁆ ∈ M.toSubmodule ⊔ PJ.toSubmodule
        rw [Submodule.mem_sup] at hu hv ⊢
        obtain ⟨m₁, hm₁, x₁, hx₁, rfl⟩ := hu
        obtain ⟨m₂, hm₂, x₂, hx₂, rfl⟩ := hv
        refine ⟨⁅m₁, m₂⁆, M.lie_mem hm₁ hm₂, ⁅m₁, x₂⁆ - ⁅m₂, x₁⁆ + ⁅x₁, x₂⁆,
          PJ.add_mem (PJ.sub_mem (hM_norm m₁ hm₁ x₂ hx₂) (hM_norm m₂ hm₂ x₁ hx₁))
            (PJ.lie_mem hx₁ hx₂), ?_⟩
        rw [witt_add_lie, witt_lie_add, witt_lie_add, ← lie_skew m₂ x₁]
        abel }
  have hM_le_M₁ : M ≤ M₁ := fun _ hm => Submodule.mem_sup_left hm
  have hM₁_ne_top : M₁ ≠ ⊤ := by
    intro htop
    let IPJ : LieIdeal K (Witt K n) :=
      { PJ.toSubmodule with
        lie_mem := by
          intro z y hy
          have hz : z ∈ M.toSubmodule ⊔ PJ.toSubmodule := by
            change z ∈ M₁; rw [htop]; exact trivial
          obtain ⟨m, hm, x, hx, rfl⟩ := Submodule.mem_sup.mp hz
          rw [witt_add_lie]
          exact PJ.add_mem (hM_norm m hm y hy) (PJ.lie_mem hx hy) }
    have hIPJ_ne_bot : IPJ ≠ ⊥ := by
      obtain ⟨y, hyJ, hy0⟩ : ∃ y ∈ J, y ≠ 0 := by
        by_contra hall; push Not at hall; apply hJ0; ext y
        simp only [LieSubmodule.mem_bot]
        exact ⟨fun hy => hall y hy, fun hy => hy ▸ J.zero_mem⟩
      intro hbot
      have hyPJ : (y : Witt K n) ∈ IPJ :=
        le_top_idealMulLieSubalgebra Jsub
          ((LieSubalgebra.mem_map M.incl J.toLieSubalgebra _).mpr ⟨y, hyJ, rfl⟩)
      rw [hbot, LieSubmodule.mem_bot] at hyPJ
      exact hy0 (Subtype.ext hyPJ)
    have hIPJ_top : IPJ = ⊤ := ideal_eq_top_of_ne_bot hIPJ_ne_bot
    have hPJ_univ : (PJ : Set (Witt K n)) = Set.univ := by
      ext z
      exact ⟨fun _ => trivial, fun _ => by change z ∈ IPJ; rw [hIPJ_top]; exact trivial⟩
    have hrk_eq := subsetRank_idealMulLieSubalgebra (K := K) (n := n) top_ne_bot Jsub
    rw [hPJ_univ, subsetRank_univ_witt, hJsub_set] at hrk_eq
    omega
  have hM₁_eq : M₁ = M := by
    by_contra hne
    exact hM₁_ne_top (hM_max.2 M₁ (lt_of_le_of_ne hM_le_M₁ (Ne.symm hne)))
  have hPJ_le_M : PJ ≤ M := fun x hx => hM₁_eq ▸ Submodule.mem_sup_right hx
  let Jtilde : LieIdeal K M :=
    { carrier := {x : M | (x : Witt K n) ∈ PJ}
      add_mem' := fun hx hy => PJ.add_mem hx hy
      zero_mem' := PJ.zero_mem
      smul_mem' := fun c _ hx => PJ.smul_mem c hx
      lie_mem := fun {m x} hx => hM_norm m.1 m.2 x.1 hx }
  have hJtilde_poly : IsPolynomialIdeal Jtilde := by
    rw [isPolynomialIdeal_iff]
    intro f x hx
    have hfx : f • (x : Witt K n) ∈ PJ :=
      (isPolynomialSubalgebra_iff _).mp (isPolynomialSubalgebra_idealMulLieSubalgebra ⊤ Jsub) f hx
    exact ⟨⟨f • (x : Witt K n), hPJ_le_M hfx⟩, hfx, rfl⟩
  have hJ_le_tilde : J ≤ Jtilde := fun y hy =>
    le_top_idealMulLieSubalgebra Jsub
      ((LieSubalgebra.mem_map M.incl J.toLieSubalgebra _).mpr ⟨y, hy, rfl⟩)
  exact hJ_le_tilde.trans (le_maxPolyIdeal_of_isPolynomialIdeal hJtilde_poly)

private lemma eq_top_of_pderiv_invariant {I : Ideal (Poly K n)} (hI : I ≠ ⊥)
    (hinv : ∀ j : Fin n, ∀ f ∈ I, MvPolynomial.pderiv j f ∈ I) :
    (1 : Poly K n) ∈ I := by
  obtain ⟨f₀, hf₀I, hf₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hind : ∀ (d : ℕ) (f : Poly K n),
      f ∈ I → f ≠ 0 → f.totalDegree ≤ d → (1 : Poly K n) ∈ I := by
    intro d
    induction d with
    | zero =>
      intro f hfI hf0 hd0
      let c : K := f.coeff 0
      have hfC : f = C c := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd0)
      have hc0 : c ≠ 0 := fun hc => hf0 (by rw [hfC, hc, map_zero])
      have hmul : C c⁻¹ * f ∈ I := I.mul_mem_left _ hfI
      rwa [hfC, ← C_mul, inv_mul_cancel₀ hc0, C_1] at hmul
    | succ d ih =>
      intro f hfI hf0 hle
      by_cases hdeg0 : f.totalDegree = 0
      · exact ih f hfI hf0 (hdeg0 ▸ Nat.zero_le d)
      · have hvars : f.vars.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          rw [vars_eq_empty_iff_eq_C.mp hempty, totalDegree_C] at hdeg0
          exact hdeg0 rfl
        obtain ⟨j, hj⟩ := hvars
        have hpne : MvPolynomial.pderiv j f ≠ 0 :=
          fun hp0 => (pderiv_eq_zero_iff_notMem_vars.mp hp0) hj
        have hplt := totalDegree_pderiv_lt hpne
        exact ih (MvPolynomial.pderiv j f) (hinv j f hfI) hpne (by omega)
  exact hind f₀.totalDegree f₀ hf₀I hf₀ le_rfl

/-- If $M \le W_n(K)$ is a maximal subalgebra that is not a polynomial subalgebra, then every
polynomial ideal $M_0 \trianglelefteq M$ has rank strictly less than $n$. -/
theorem moduleRank_idealPolySubmodule_lt_of_not_isPolynomialSubalgebra
    {M : LieSubalgebra K (Witt K n)} (hM_max : IsCoatom M)
    (hM_nonpoly : ¬ IsPolynomialSubalgebra M) {M₀ : LieIdeal K M} (hM₀ : IsPolynomialIdeal M₀) :
    moduleRank (K := K) n (idealPolySubmodule M₀ hM₀) < n := by
  let N₀ : Submodule (Poly K n) (Witt K n) := idealPolySubmodule M₀ hM₀
  have hle : moduleRank (K := K) n N₀ ≤ n := moduleRank_le_witt N₀
  by_contra hnot_lt
  change ¬ moduleRank (K := K) n N₀ < n at hnot_lt
  have hrk_eq : moduleRank (K := K) n N₀ = n := by omega
  have hN₀_sub_M : ∀ x ∈ N₀, x ∈ M := fun x hx => by
    obtain ⟨E, _, rfl⟩ := (mem_idealPolySubmodule hM₀).mp hx; exact E.2
  let I : Ideal (Poly K n) :=
    { carrier := {f : Poly K n | ∀ Y : Witt K n, f • Y ∈ N₀}
      add_mem' := fun hf hg Y => by rw [add_smul]; exact N₀.add_mem (hf Y) (hg Y)
      zero_mem' := fun Y => by rw [zero_smul]; exact N₀.zero_mem
      smul_mem' := fun c f hf Y => by rw [smul_eq_mul, mul_smul]; exact N₀.smul_mem c (hf Y) }
  have hI_ne_bot : I ≠ ⊥ := by
    obtain ⟨h, hh0, hh⟩ := exists_nonzero_smul_witt_le_of_moduleRank_eq hrk_eq
    intro hbot
    have hhI : h ∈ I := hh
    rw [hbot, Submodule.mem_bot] at hhI
    exact hh0 hhI
  let LI : LieSubalgebra K (Witt K n) :=
    { carrier := {D : Witt K n | ∀ f ∈ I, D f ∈ I}
      add_mem' := fun h₁ h₂ f hf => I.add_mem (h₁ f hf) (h₂ f hf)
      zero_mem' := fun _ _ => I.zero_mem
      smul_mem' := fun c D hD f hf => by
        rw [smul_apply, Algebra.smul_def]; exact I.mul_mem_left _ (hD f hf)
      lie_mem' := fun {D₁ D₂} h₁ h₂ f hf => by
        rw [Derivation.commutator_apply]
        exact I.sub_mem (h₁ (D₂ f) (h₂ f hf)) (h₂ (D₁ f) (h₁ f hf)) }
  have hLI_poly : IsPolynomialSubalgebra LI := by
    rw [isPolynomialSubalgebra_iff]
    intro g D hD f hf
    rw [smul_apply, smul_eq_mul]
    exact I.mul_mem_left g (hD f hf)
  have hM_le_LI : M ≤ LI := by
    intro D hD f hf Y
    obtain ⟨E, hEM₀, hEY⟩ := (mem_idealPolySubmodule hM₀).mp (hf Y)
    have hbr_N₀ : ⁅D, f • Y⁆ ∈ N₀ := by
      rw [← hEY]
      exact (mem_idealPolySubmodule hM₀).mpr ⟨⁅(⟨D, hD⟩ : M), E⁆, M₀.lie_mem hEM₀, rfl⟩
    have hbr_eq := bracket_smul_smul (1 : Poly K n) f D Y
    rw [one_smul, one_mul, one_mul, Derivation.map_one_eq_zero, mul_zero, zero_smul, sub_zero]
      at hbr_eq
    have hsub : ⁅D, f • Y⁆ - f • ⁅D, Y⁆ ∈ N₀ := N₀.sub_mem hbr_N₀ (hf ⁅D, Y⁆)
    rwa [hbr_eq, add_sub_cancel_right] at hsub
  by_cases hMLI : M = LI
  · exact hM_nonpoly (hMLI ▸ hLI_poly)
  · have hLI_top : LI = ⊤ := hM_max.2 LI (lt_of_le_of_ne hM_le_LI hMLI)
    have hpderiv : ∀ j : Fin n, ∀ f ∈ I, MvPolynomial.pderiv j f ∈ I := fun j f hf => by
      have hj : (MvPolynomial.pderiv j : Witt K n) ∈ LI := by rw [hLI_top]; exact trivial
      exact hj f hf
    have h1I : (1 : Poly K n) ∈ I := eq_top_of_pderiv_invariant hI_ne_bot hpderiv
    refine hM_max.1 (eq_top_iff.mpr fun Y _ => ?_)
    have h1Y : (1 : Poly K n) • Y ∈ N₀ := h1I Y
    rw [one_smul] at h1Y
    exact hN₀_sub_M Y h1Y

/-- Structure of maximal non-polynomial subalgebras: if $M \le W_n(K)$ is a maximal subalgebra
that is not a polynomial subalgebra and contains a nonzero ideal of rank $\le n - 1$, then $M$
has a unique maximal (by inclusion) polynomial ideal $M_0$, $M_0$ is nonzero of rank $k < n$, and
$M / M_0$ contains no nonzero ideals of rank $< n - k$. -/
theorem maximal_nonpoly_unique_max_poly_ideal {M : LieSubalgebra K (Witt K n)}
    (hM_max : IsCoatom M) (hM_nonpoly : ¬ IsPolynomialSubalgebra M)
    (hJ_ex : ∃ J : LieIdeal K M, J ≠ ⊥ ∧
      subsetRank (K := K) n (Subtype.val '' (J : Set M)) ≤ n - 1) :
    ∃! M₀ : LieIdeal K M,
      ∃ (hM₀ : IsPolynomialIdeal M₀),
        M₀ ≠ ⊥ ∧
        (∀ I : LieIdeal K M, IsPolynomialIdeal I → M₀ ≤ I → I = M₀) ∧
        moduleRank (K := K) n (idealPolySubmodule M₀ hM₀) < n ∧
        ∀ Q : LieIdeal K (M ⧸ M₀), Q ≠ ⊥ →
          n - moduleRank (K := K) n (idealPolySubmodule M₀ hM₀) ≤ quotientIdealRank hM₀ Q := by
  have hn : 0 < n := pos_of_ne_top_subalgebra hM_max.1
  let M₀ : LieIdeal K M := maxPolyIdeal M
  have hM₀ : IsPolynomialIdeal M₀ := isPolynomialIdeal_maxPolyIdeal M
  obtain ⟨J₀, hJ₀_ne, hJ₀_rk⟩ := hJ_ex
  have hJ₀_le : J₀ ≤ M₀ := le_maxPolyIdeal_of_subsetRank_lt hM_max (by omega)
  have hM₀_ne : M₀ ≠ ⊥ := fun hbot => hJ₀_ne (le_bot_iff.mp (hbot ▸ hJ₀_le))
  have hM₀_max : ∀ I : LieIdeal K M, IsPolynomialIdeal I → M₀ ≤ I → I = M₀ :=
    fun I hI hle => le_antisymm (le_maxPolyIdeal_of_isPolynomialIdeal hI) hle
  have hk_lt : moduleRank (K := K) n (idealPolySubmodule M₀ hM₀) < n :=
    moduleRank_idealPolySubmodule_lt_of_not_isPolynomialSubalgebra hM_max hM_nonpoly hM₀
  have hquot : ∀ Q : LieIdeal K (M ⧸ M₀), Q ≠ ⊥ →
      n - moduleRank (K := K) n (idealPolySubmodule M₀ hM₀) ≤ quotientIdealRank hM₀ Q := by
    intro Q hQ_ne
    by_contra hlt
    push Not at hlt
    let J : LieIdeal K M := Q.comap M₀.mkQ
    have hadd := moduleRank_add_quotientIdealRank hM₀ Q
    change moduleRank (K := K) n (idealPolySubmodule M₀ hM₀) + quotientIdealRank hM₀ Q =
      subsetRank (K := K) n (Subtype.val '' (J : Set M)) at hadd
    have hJ_le_M₀ : J ≤ M₀ := le_maxPolyIdeal_of_subsetRank_lt hM_max (by omega)
    apply hQ_ne
    ext q
    simp only [LieSubmodule.mem_bot]
    refine ⟨fun hq => ?_, fun hq => hq ▸ Q.zero_mem⟩
    obtain ⟨x, rfl⟩ := LieIdeal.surjective_mkQ M₀ q
    exact (M₀.mkQ_eq_zero).mpr (hJ_le_M₀ hq)
  refine ⟨M₀, ⟨hM₀, hM₀_ne, hM₀_max, hk_lt, hquot⟩, ?_⟩
  rintro M₁ ⟨hM₁, _, hM₁_max, _, _⟩
  exact eq_maxPolyIdeal_of_maximal hM₁ hM₁_max

/-- Dichotomy theorem for maximal subalgebras $M \le W_n(K)$ of rank $n$:
(1) if $M$ is not a polynomial subalgebra and contains a nonzero ideal of rank $\le n - 1$, then
$M$ has a unique maximal polynomial ideal $M_0 \ne \bot$ of rank $k < n$ such that $M / M_0$ has
no nonzero ideals of rank $< n - k$;
(2) if $M$ is a polynomial subalgebra, then $M$ contains $I W_n(K)$ of rank $n$ for some nonzero
proper ideal $I \trianglelefteq P_n$. -/
theorem maximal_rank_eq_poly_or_nonpoly {M : LieSubalgebra K (Witt K n)}
    (hM_max : IsCoatom M) (hM_rk : subsetRank (K := K) n (M : Set (Witt K n)) = n) :
    ((¬ IsPolynomialSubalgebra M →
        (∃ J : LieIdeal K M, J ≠ ⊥ ∧
          subsetRank (K := K) n (Subtype.val '' (J : Set M)) ≤ n - 1) →
        ∃! M₀ : LieIdeal K M,
          ∃ (hM₀ : IsPolynomialIdeal M₀),
            M₀ ≠ ⊥ ∧
            (∀ I : LieIdeal K M, IsPolynomialIdeal I → M₀ ≤ I → I = M₀) ∧
            moduleRank (K := K) n (idealPolySubmodule M₀ hM₀) < n ∧
            ∀ Q : LieIdeal K (M ⧸ M₀), Q ≠ ⊥ →
              n - moduleRank (K := K) n (idealPolySubmodule M₀ hM₀) ≤
                quotientIdealRank hM₀ Q) ∧
      (IsPolynomialSubalgebra M →
        ∃ I : Ideal (Poly K n), I ≠ ⊥ ∧ I ≠ ⊤ ∧
          idealMulLieSubalgebra I ⊤ ≤ M ∧
          subsetRank (K := K) n (idealMulLieSubalgebra I ⊤ : Set (Witt K n)) = n)) := by
  refine ⟨fun hnonpoly hJ_ex => maximal_nonpoly_unique_max_poly_ideal hM_max hnonpoly hJ_ex,
    fun hpoly => ?_⟩
  obtain ⟨I, hI_bot, hIW_le, hIW_rk⟩ :=
    exists_ideal_mul_witt_le_of_isPolynomialSubalgebra hpoly hM_rk
  refine ⟨I, hI_bot, fun htop => ?_, hIW_le, hIW_rk⟩
  subst htop
  exact hM_max.1 (top_unique ((le_top_idealMulLieSubalgebra ⊤).trans hIW_le))

end MaximalRankStructure

section PolynomialMaximalWitness

/-- The polynomial Lie subalgebra $\{D \in W_n(K) \mid x_0 \mid D(x_0)\} \le W_n(K)$ of
derivations preserving the principal ideal $(x_0) \trianglelefteq P_n$ for $n \ge 1$. -/
def firstVarVanishSubalgebra (K : Type*) (n : ℕ) [CommRing K] (hn : 0 < n) :
    LieSubalgebra K (Witt K n) where
  carrier := {D : Witt K n | (X ⟨0, hn⟩ : Poly K n) ∣ D (X ⟨0, hn⟩)}
  add_mem' {D₁ D₂} h₁ h₂ := by
    change (X ⟨0, hn⟩ : Poly K n) ∣ (D₁ + D₂) (X ⟨0, hn⟩)
    rw [add_apply]; exact dvd_add h₁ h₂
  zero_mem' := by
    change (X ⟨0, hn⟩ : Poly K n) ∣ (0 : Witt K n) (X ⟨0, hn⟩)
    rw [zero_apply]; exact dvd_zero _
  smul_mem' c {D} hD := by
    change (X ⟨0, hn⟩ : Poly K n) ∣ (c • D) (X ⟨0, hn⟩)
    rw [smul_apply, Algebra.smul_def]; exact dvd_mul_of_dvd_right hD _
  lie_mem' {D₁ D₂} h₁ h₂ := by
    obtain ⟨g₁, hg₁⟩ := h₁; obtain ⟨g₂, hg₂⟩ := h₂
    change (X ⟨0, hn⟩ : Poly K n) ∣ ⁅D₁, D₂⁆ (X ⟨0, hn⟩)
    rw [Derivation.commutator_apply, hg₂, hg₁,
      D₁.leibniz (X ⟨0, hn⟩) g₂, D₂.leibniz (X ⟨0, hn⟩) g₁, hg₁, hg₂]
    simp only [smul_eq_mul]
    exact ⟨D₁ g₂ - D₂ g₁, by ring⟩

/-- Membership criterion for `firstVarVanishSubalgebra`. -/
@[simp]
theorem mem_firstVarVanishSubalgebra_iff {K : Type*} [CommRing K] {n : ℕ} (hn : 0 < n)
    {D : Witt K n} :
    D ∈ firstVarVanishSubalgebra K n hn ↔ (X ⟨0, hn⟩ : Poly K n) ∣ D (X ⟨0, hn⟩) :=
  Iff.rfl

/-- `firstVarVanishSubalgebra K n hn` is a polynomial subalgebra of `W_n(K)`. -/
theorem isPolynomialSubalgebra_firstVarVanishSubalgebra (K : Type*) [CommRing K] {n : ℕ}
    (hn : 0 < n) :
    IsPolynomialSubalgebra (firstVarVanishSubalgebra K n hn) := by
  rw [isPolynomialSubalgebra_iff]
  intro f D hD
  rw [mem_firstVarVanishSubalgebra_iff] at hD ⊢
  rw [smul_apply, smul_eq_mul]
  exact dvd_mul_of_dvd_right hD f

/-- Over any integral domain $K$, `firstVarVanishSubalgebra K n hn` has full rank $n$
over $P_n$. -/
theorem subsetRank_firstVarVanishSubalgebra (K : Type*) [CommRing K] [IsDomain K] {n : ℕ}
    (hn : 0 < n) :
    subsetRank (K := K) n (firstVarVanishSubalgebra K n hn : Set (Witt K n)) = n := by
  let I₀ : Ideal (Poly K n) := Ideal.span {X (⟨0, hn⟩ : Fin n)}
  have hI₀ : I₀ ≠ ⊥ :=
    (Ideal.span_singleton_eq_bot.not).mpr (MvPolynomial.X_ne_zero (⟨0, hn⟩ : Fin n))
  have hle : (idealMulLieSubalgebra I₀ ⊤ : Set (Witt K n)) ⊆ firstVarVanishSubalgebra K n hn := by
    intro D hD
    rw [SetLike.mem_coe, mem_idealMulLieSubalgebra_iff] at hD
    let N : Submodule (Poly K n) (Witt K n) :=
      polySubmodule (firstVarVanishSubalgebra K n hn)
        (isPolynomialSubalgebra_firstVarVanishSubalgebra K hn)
    have hsub : idealMulSubmodule I₀ ((⊤ : LieSubalgebra K (Witt K n)) : Set (Witt K n)) ≤ N := by
      refine idealMulSubmodule_le_of_smul_mem fun f hf E _ => ?_
      rw [mem_polySubmodule, mem_firstVarVanishSubalgebra_iff, smul_apply, smul_eq_mul]
      exact dvd_mul_of_dvd_left (Ideal.mem_span_singleton.mp hf) _
    exact (mem_polySubmodule _ _).mp (hsub hD)
  have hrk_low :
      n ≤ subsetRank (K := K) n (firstVarVanishSubalgebra K n hn : Set (Witt K n)) := by
    have htop_univ : ((⊤ : LieSubalgebra K (Witt K n)) : Set (Witt K n)) = Set.univ := rfl
    have h1 := subsetRank_witt_mono hle
    rwa [subsetRank_idealMulLieSubalgebra hI₀ ⊤, htop_univ, subsetRank_univ_witt] at h1
  exact le_antisymm (subsetRank_le_witt _) hrk_low

private lemma split_by_var {K : Type*} [Field K] [CharZero K] {n : ℕ} (i₀ : Fin n)
    (p : Poly K n) :
    ∃ u q : Poly K n, i₀ ∉ u.vars ∧ p = u + X i₀ * q := by
  classical
  let s₀ := p.support.filter fun d => d i₀ = 0
  let s₁ := p.support.filter fun d => d i₀ ≠ 0
  let u : Poly K n := ∑ d ∈ s₀, monomial d (p.coeff d)
  let q : Poly K n := ∑ d ∈ s₁, monomial (d - Finsupp.single i₀ 1) (p.coeff d)
  have hu_pderiv : MvPolynomial.pderiv i₀ u = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [pderiv_monomial, (Finset.mem_filter.mp hd).2, Nat.cast_zero, mul_zero, map_zero]
  have hu_vars : i₀ ∉ u.vars := pderiv_eq_zero_iff_notMem_vars.mp hu_pderiv
  have hXq : X i₀ * q = ∑ d ∈ s₁, monomial d (p.coeff d) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : d i₀ ≠ 0 := (Finset.mem_filter.mp hd).2
    have hidx : Finsupp.single i₀ 1 + (d - Finsupp.single i₀ 1) = d := by
      ext k
      by_cases hk : k = i₀
      · subst hk
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]
        omega
      · simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply, Ne.symm hk, ↓reduceIte, zero_add, tsub_zero]
    rw [X, monomial_mul_monomial, one_mul, hidx]
  have hp_eq : u + X i₀ * q = p := by
    rw [hXq]
    change (∑ d ∈ p.support with d i₀ = 0, monomial d (p.coeff d)) +
      (∑ d ∈ p.support with ¬ d i₀ = 0, monomial d (p.coeff d)) = p
    rw [Finset.sum_filter_add_sum_filter_not]
    exact p.as_sum.symm
  exact ⟨u, q, hu_vars, hp_eq.symm⟩

/-- Over a characteristic-zero field $K$, `firstVarVanishSubalgebra K n hn` is a maximal Lie
subalgebra of $W_n(K)$ (`IsCoatom`). -/
theorem isCoatom_firstVarVanishSubalgebra (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (hn : 0 < n) :
    IsCoatom (firstVarVanishSubalgebra K n hn) := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  let N : LieSubalgebra K (Witt K n) := firstVarVanishSubalgebra K n hn
  have hne_top : N ≠ ⊤ := by
    intro htop
    have hp : (MvPolynomial.pderiv i₀ : Witt K n) ∈ N := by rw [htop]; exact trivial
    rw [mem_firstVarVanishSubalgebra_iff, pderiv_X_self] at hp
    obtain ⟨q, hq⟩ := hp
    have heval := congrArg (MvPolynomial.eval (0 : Fin n → K)) hq
    rw [map_one, map_mul, eval_X, Pi.zero_apply, zero_mul] at heval
    exact one_ne_zero heval
  refine ⟨hne_top, fun S hNS => ?_⟩
  have hother : ∀ (i : Fin n), i ≠ i₀ → ∀ g : Poly K n,
      g • (MvPolynomial.pderiv i : Witt K n) ∈ S := fun i hi g => hNS.le <| by
    rw [mem_firstVarVanishSubalgebra_iff, smul_apply, smul_eq_mul,
      pderiv_X_of_ne hi.symm, mul_zero]
    exact dvd_zero _
  have hmulX : ∀ q : Poly K n,
      (X i₀ * q) • (MvPolynomial.pderiv i₀ : Witt K n) ∈ S := fun q => hNS.le <| by
    rw [mem_firstVarVanishSubalgebra_iff, smul_apply, smul_eq_mul, pderiv_X_self, mul_one]
    exact dvd_mul_right (X i₀) q
  obtain ⟨D, hDS, hDN⟩ := IsConcreteLE.exists_of_lt hNS
  have hD0_in : D (X i₀) • (MvPolynomial.pderiv i₀ : Witt K n) ∈ S := by
    have hrest : (∑ i ∈ Finset.univ.erase i₀, D (X i) • (MvPolynomial.pderiv i : Witt K n)) ∈ S :=
      S.sum_mem fun i hi => hother i (Finset.ne_of_mem_erase hi) (D (X i))
    have hsum : D (X i₀) • (MvPolynomial.pderiv i₀ : Witt K n) +
        ∑ i ∈ Finset.univ.erase i₀, D (X i) • (MvPolynomial.pderiv i : Witt K n) = D := by
      rw [Finset.add_sum_erase Finset.univ
        (fun i : Fin n => D (X i) • (MvPolynomial.pderiv i : Witt K n))
        (Finset.mem_univ i₀), sum_smul_pderiv]
    have hDS' : D (X i₀) • (MvPolynomial.pderiv i₀ : Witt K n) +
        ∑ i ∈ Finset.univ.erase i₀, D (X i) • (MvPolynomial.pderiv i : Witt K n) ∈ S := by
      rwa [hsum]
    have hsub := S.sub_mem hDS' hrest
    rwa [add_sub_cancel_right] at hsub
  obtain ⟨u, q, hu_vars, hDX_eq⟩ := split_by_var i₀ (D (X i₀))
  have hu_ne : u ≠ 0 := fun hu0 => hDN <| by
    rw [mem_firstVarVanishSubalgebra_iff, hDX_eq, hu0, zero_add]
    exact dvd_mul_right (X i₀) q
  have hu_in : u • (MvPolynomial.pderiv i₀ : Witt K n) ∈ S := by
    have hsub := S.sub_mem hD0_in (hmulX q)
    rwa [hDX_eq, add_smul, add_sub_cancel_right] at hsub
  have hpderiv_in : (MvPolynomial.pderiv i₀ : Witt K n) ∈ S := by
    have hind : ∀ (d : ℕ) (v : Poly K n), v ≠ 0 → i₀ ∉ v.vars → v.totalDegree ≤ d →
        v • (MvPolynomial.pderiv i₀ : Witt K n) ∈ S →
        (MvPolynomial.pderiv i₀ : Witt K n) ∈ S := by
      intro d
      induction d with
      | zero =>
        intro v hv0 _ hd0 hvS
        have hvC : v = C (v.coeff 0) :=
          totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd0)
        have hc0 : v.coeff 0 ≠ 0 := fun hc => hv0 (by rw [hvC, hc, map_zero])
        have hsmul_eq : (C (v.coeff 0) : Poly K n) • (MvPolynomial.pderiv i₀ : Witt K n) =
            (v.coeff 0 : K) • (MvPolynomial.pderiv i₀ : Witt K n) := by
          apply Derivation.ext; intro g; simp [smul_apply, smul_eq_mul, Algebra.smul_def]
        rw [hvC, hsmul_eq] at hvS
        have hinv := S.smul_mem (v.coeff 0)⁻¹ hvS
        rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at hinv
      | succ d ih =>
        intro v hv0 hvars hle hvS
        by_cases hvdeg : v.totalDegree = 0
        · exact ih v hv0 hvars (hvdeg ▸ Nat.zero_le d) hvS
        · have hne : v.vars.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            rw [vars_eq_empty_iff_eq_C.mp hempty, totalDegree_C] at hvdeg
            exact hvdeg rfl
          obtain ⟨j, hj⟩ := hne
          have hji : j ≠ i₀ := fun heq => hvars (heq ▸ hj)
          have hpj_in : (MvPolynomial.pderiv j : Witt K n) ∈ S := by simpa using hother j hji 1
          have hbr_in :
              ⁅(MvPolynomial.pderiv j : Witt K n), v • (MvPolynomial.pderiv i₀ : Witt K n)⁆ ∈ S :=
            S.lie_mem hpj_in hvS
          have hbr_eq := bracket_smul_pderiv (1 : Poly K n) v j i₀
          rw [one_smul, one_mul, Derivation.map_one_eq_zero, mul_zero, zero_smul, sub_zero]
            at hbr_eq
          rw [hbr_eq] at hbr_in
          have hpne : MvPolynomial.pderiv j v ≠ 0 :=
            fun hp0 => (pderiv_eq_zero_iff_notMem_vars.mp hp0) hj
          have hpvars : i₀ ∉ (MvPolynomial.pderiv j v).vars := by
            rw [← pderiv_eq_zero_iff_notMem_vars, pderiv_comm,
              pderiv_eq_zero_iff_notMem_vars.mpr hvars, map_zero]
          have hplt := totalDegree_pderiv_lt hpne
          exact ih (MvPolynomial.pderiv j v) hpne hpvars (by omega) hbr_in
    exact hind u.totalDegree u hu_ne hu_vars le_rfl hu_in
  rw [eq_top_iff]
  intro E _
  have hall0 : ∀ f : Poly K n, f • (MvPolynomial.pderiv i₀ : Witt K n) ∈ S := by
    intro f
    have hbr_in :
        ⁅(MvPolynomial.pderiv i₀ : Witt K n),
          (X i₀ * f) • (MvPolynomial.pderiv i₀ : Witt K n)⁆ ∈ S :=
      S.lie_mem hpderiv_in (hmulX f)
    have h := bracket_smul_pderiv (1 : Poly K n) (X i₀ * f) i₀ i₀
    rw [one_smul, one_mul, Derivation.map_one_eq_zero, mul_zero, zero_smul, sub_zero,
      Derivation.leibniz, pderiv_X_self] at h
    simp only [smul_eq_mul, mul_one, add_smul] at h
    have hsub := S.sub_mem hbr_in (hmulX (MvPolynomial.pderiv i₀ f))
    rwa [h, add_sub_cancel_left] at hsub
  rw [← sum_smul_pderiv E]
  refine S.sum_mem fun i _ => ?_
  by_cases hi : i = i₀
  · exact hi ▸ hall0 (E (X i₀))
  · exact hother i hi (E (X i))

/-- Non-vacuity witness for the polynomial branch of `maximal_rank_eq_poly_or_nonpoly`:
for every $n \ge 1$ over a characteristic-zero field $K$, `firstVarVanishSubalgebra K n hn` is a
maximal polynomial subalgebra of rank $n$ containing $I W_n(K)$ of rank $n$ for a nonzero proper
ideal $I \trianglelefteq P_n$. -/
theorem firstVarVanishSubalgebra_contains_idealMul_witt (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hn : 0 < n) :
    ∃ I : Ideal (Poly K n), I ≠ ⊥ ∧ I ≠ ⊤ ∧
      idealMulLieSubalgebra I ⊤ ≤ firstVarVanishSubalgebra K n hn ∧
      subsetRank (K := K) n (idealMulLieSubalgebra I ⊤ : Set (Witt K n)) = n :=
  (maximal_rank_eq_poly_or_nonpoly (isCoatom_firstVarVanishSubalgebra K hn)
    (subsetRank_firstVarVanishSubalgebra K hn)).2
    (isPolynomialSubalgebra_firstVarVanishSubalgebra K hn)

end PolynomialMaximalWitness

section NonPolyMaximalWitnessAndErrata

/-- Every subalgebra $m_s(K) \le W_n(K)$ has full $P_n$-rank $n$ over an integral domain $K$,
since it contains all coordinate partial derivatives $\partial_{x_i}$. -/
theorem subsetRank_maxSubalgebra (K : Type*) [CommRing K] [IsDomain K] (n s : ℕ) :
    subsetRank (K := K) n (maxSubalgebra K n s : Set (Witt K n)) = n := by
  have hspan : Submodule.span (Poly K n) (maxSubalgebra K n s : Set (Witt K n)) = ⊤ := by
    rw [eq_top_iff]
    intro D _
    rw [← sum_smul_pderiv D]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ (D (X i)) (Submodule.subset_span (pderiv_mem_maxSubalgebra i))
  rw [subsetRank_def, hspan, moduleRank_top, moduleRank_witt]

/-- For $1 \le s < n$ over any nontrivial commutative ring $K$, $m_s(K)$ is not a polynomial
subalgebra of $W_n(K)$: $\partial_{x_0} \in m_s(K)$ whereas $x_s \partial_{x_0} \notin m_s(K)$. -/
theorem not_isPolynomialSubalgebra_maxSubalgebra (K : Type*) [CommRing K] [Nontrivial K]
    {n s : ℕ} (hs₁ : 1 ≤ s) (hs₂ : s < n) :
    ¬ IsPolynomialSubalgebra (maxSubalgebra K n s) := by
  intro hpoly
  let i₀ : Fin n := ⟨0, lt_of_lt_of_le (by omega : 0 < s) hs₂.le⟩
  let j₀ : Fin n := ⟨s, hs₂⟩
  have hmem := (isPolynomialSubalgebra_iff _).mp hpoly (X j₀)
    (pderiv_mem_maxSubalgebra (K := K) (n := n) (s := s) i₀)
  have hsupp := (mem_maxSubalgebra_iff.mp hmem) i₀ (by change 0 < s; omega)
  have heval : ((X j₀ : Poly K n) • (MvPolynomial.pderiv i₀ : Witt K n)) (X i₀) = X j₀ := by
    simp [smul_apply, smul_eq_mul]
  rw [heval, MvPolynomial.mem_supported] at hsupp
  have hj_mem : j₀ ∈ (X j₀ : Poly K n).vars := by
    rw [MvPolynomial.vars_X]
    exact Finset.mem_singleton_self j₀
  have hlt : j₀.1 < s := hsupp hj_mem
  exact (lt_irrefl s) hlt

/-- Over an integral domain $K$, the ideal $I_s \trianglelefteq m_s(K)$ has $P_n$-rank at most
$n - s$. -/
theorem subsetRank_idealS_le (K : Type*) [CommRing K] [IsDomain K] (n s : ℕ) :
    subsetRank (K := K) n
      (Subtype.val '' (idealS K n s : Set (maxSubalgebra K n s))) ≤ n - s := by
  refine subsetRank_le_of_vanish_init ?_
  rintro _ ⟨D, hD, rfl⟩ i hi
  exact (mem_idealS_iff.mp hD) i hi

/-- **Intended-domain non-vacuity of `th:poly` (1)**: for every $1 \le s < n$ over any
characteristic-zero field $K$, $m_s(K) \le W_n(K)$ jointly satisfies all hypotheses of
`maximal_nonpoly_unique_max_poly_ideal` and `maximal_rank_eq_poly_or_nonpoly` (non-polynomial
branch), and therefore possesses a unique maximal polynomial ideal $M_0 \ne \bot$ of rank
$k < n$ with no nonzero quotient ideals of rank $< n - k$. -/
theorem maxSubalgebra_nonpoly_witness (K : Type*) [Field K] [CharZero K] {n s : ℕ}
    (hs₁ : 1 ≤ s) (hs₂ : s < n) :
    IsCoatom (maxSubalgebra K n s) ∧
    subsetRank (K := K) n (maxSubalgebra K n s : Set (Witt K n)) = n ∧
    ¬ IsPolynomialSubalgebra (maxSubalgebra K n s) ∧
    (∃ J : LieIdeal K (maxSubalgebra K n s), J ≠ ⊥ ∧
      subsetRank (K := K) n (Subtype.val '' (J : Set (maxSubalgebra K n s))) ≤ n - 1) ∧
    (∃! M₀ : LieIdeal K (maxSubalgebra K n s),
      ∃ (hM₀ : IsPolynomialIdeal M₀),
        M₀ ≠ ⊥ ∧
        (∀ I : LieIdeal K (maxSubalgebra K n s), IsPolynomialIdeal I → M₀ ≤ I → I = M₀) ∧
        moduleRank (K := K) n (idealPolySubmodule M₀ hM₀) < n ∧
        ∀ Q : LieIdeal K (maxSubalgebra K n s ⧸ M₀), Q ≠ ⊥ →
          n - moduleRank (K := K) n (idealPolySubmodule M₀ hM₀) ≤ quotientIdealRank hM₀ Q) := by
  have hmax : IsCoatom (maxSubalgebra K n s) := maxSubalgebra_isCoatom hs₁ hs₂
  have hrk : subsetRank (K := K) n (maxSubalgebra K n s : Set (Witt K n)) = n :=
    subsetRank_maxSubalgebra K n s
  have hnonpoly : ¬ IsPolynomialSubalgebra (maxSubalgebra K n s) :=
    not_isPolynomialSubalgebra_maxSubalgebra K hs₁ hs₂
  have hJ : ∃ J : LieIdeal K (maxSubalgebra K n s), J ≠ ⊥ ∧
      subsetRank (K := K) n (Subtype.val '' (J : Set (maxSubalgebra K n s))) ≤ n - 1 := by
    refine ⟨idealS K n s, (idealS_unique_nontrivial hs₁ hs₂).1, ?_⟩
    exact (subsetRank_idealS_le K n s).trans (by omega)
  exact ⟨hmax, hrk, hnonpoly, hJ,
    (maximal_rank_eq_poly_or_nonpoly hmax hrk).1 hnonpoly hJ⟩

/-- **Errata counterexample for `th:poly` (1)** (`README.md#formalization-notes` Item 1): over any
field $K$ of
characteristic zero (in particular any algebraically closed field $K$ of characteristic zero),
$M = m_1(K) \le W_2(K)$ satisfies every hypothesis of `th:poly` (1), yet for its unique maximal
polynomial ideal $M_0 = \mathrm{maxPolyIdeal}(M)$ (of rank $k < 2$), the quotient $M / M_0$
does contain an ideal $Q$ (namely $Q = \bot$) of rank $< 2 - k$, showing that the qualifier
`Q ≠ ⊥` ("nonzero ideals") from the source proof is necessary in the theorem statement. -/
theorem errata_th_poly_part1_zero_ideal_counterexample
    (K : Type*) [Field K] [CharZero K] :
    let M : LieSubalgebra K (Witt K 2) := maxSubalgebra K 2 1
    let M₀ : LieIdeal K M := maxPolyIdeal M
    let hM₀ : IsPolynomialIdeal M₀ := isPolynomialIdeal_maxPolyIdeal M
    IsCoatom M ∧
    subsetRank (K := K) 2 (M : Set (Witt K 2)) = 2 ∧
    ¬ IsPolynomialSubalgebra M ∧
    (∃ J : LieIdeal K M, J ≠ ⊥ ∧
      subsetRank (K := K) 2 (Subtype.val '' (J : Set M)) ≤ 2 - 1) ∧
    (∃ Q : LieIdeal K (M ⧸ M₀),
      quotientIdealRank hM₀ Q < 2 - moduleRank (K := K) 2 (idealPolySubmodule M₀ hM₀)) := by
  dsimp only
  obtain ⟨hmax, hrk, hnonpoly, hJ, _⟩ :=
    maxSubalgebra_nonpoly_witness K (n := 2) (s := 1) le_rfl (by omega)
  have hM₀ : IsPolynomialIdeal (maxPolyIdeal (maxSubalgebra K 2 1)) :=
    isPolynomialIdeal_maxPolyIdeal _
  have hk_lt : moduleRank (K := K) 2 (idealPolySubmodule _ hM₀) < 2 :=
    moduleRank_idealPolySubmodule_lt_of_not_isPolynomialSubalgebra hmax hnonpoly hM₀
  exact ⟨hmax, hrk, hnonpoly, hJ, ⊥, quotientIdealRank_bot_lt_sub hM₀ hk_lt⟩

/-- **Unrepaired-statement counterexample for `th:poly` (1)** (`README.md#formalization-notes` Item
1): over any
field $K$ of characteristic zero, $M = m_1(K) \le W_2(K)$ satisfies all four hypotheses of
`th:poly` (1), while the literal un-repaired conclusion (without `Q ≠ ⊥`) is false. -/
theorem errata_th_poly_part1_unrepaired_false
    (K : Type*) [Field K] [CharZero K] :
    let M : LieSubalgebra K (Witt K 2) := maxSubalgebra K 2 1
    IsCoatom M ∧
    subsetRank (K := K) 2 (M : Set (Witt K 2)) = 2 ∧
    ¬ IsPolynomialSubalgebra M ∧
    (∃ J : LieIdeal K M, J ≠ ⊥ ∧
      subsetRank (K := K) 2 (Subtype.val '' (J : Set M)) ≤ 2 - 1) ∧
    ¬ (∃! M₀ : LieIdeal K M,
      ∃ (hM₀ : IsPolynomialIdeal M₀),
        (∀ I : LieIdeal K M, IsPolynomialIdeal I → M₀ ≤ I → I = M₀) ∧
        moduleRank (K := K) 2 (idealPolySubmodule M₀ hM₀) < 2 ∧
        ∀ Q : LieIdeal K (M ⧸ M₀),
          2 - moduleRank (K := K) 2 (idealPolySubmodule M₀ hM₀) ≤
            quotientIdealRank hM₀ Q) := by
  dsimp only
  obtain ⟨hmax, hrk, hnonpoly, hJ, _⟩ :=
    maxSubalgebra_nonpoly_witness K (n := 2) (s := 1) le_rfl (by omega)
  refine ⟨hmax, hrk, hnonpoly, hJ, ?_⟩
  rintro ⟨M₀, ⟨hM₀, hM₀_max, hk_lt, hquot⟩, _⟩
  have hM₀_eq : M₀ = maxPolyIdeal (maxSubalgebra K 2 1) :=
    eq_maxPolyIdeal_of_maximal hM₀ hM₀_max
  subst hM₀_eq
  have hbot := quotientIdealRank_bot_lt_sub hM₀ hk_lt
  have hle := hquot ⊥
  omega

/-- **Proof-calculation counterexample for `th_1` (1)** (`README.md#formalization-notes` Note): in
$W_2(K)$ ($s = 1$,
$j_0 = 0$, $i_0 = 1$, $c_0 = 1$), the displayed commutator
$[x_0 \partial_{x_1}, x_1 \partial_{x_0}]$ equals $x_0 \partial_{x_0} - x_1 \partial_{x_1}$
rather than $x_0 \partial_{x_0} - x_1 \partial_{x_0}$, whereas
$[x_0 \partial_{x_0}, x_1 \partial_{x_0}] = - x_1 \partial_{x_0}$. -/
theorem errata_th_1_part1_bracket_counterexample
    (K : Type*) [Field K] [CharZero K] :
    let j₀ : Fin 2 := 0
    let i₀ : Fin 2 := 1
    ⁅(X j₀ : Poly K 2) • (MvPolynomial.pderiv i₀ : Witt K 2),
      (X i₀ : Poly K 2) • (MvPolynomial.pderiv j₀ : Witt K 2)⁆ ≠
      (X j₀ : Poly K 2) • (MvPolynomial.pderiv j₀ : Witt K 2) -
        (X i₀ : Poly K 2) • (MvPolynomial.pderiv j₀ : Witt K 2) ∧
    ⁅(X j₀ : Poly K 2) • (MvPolynomial.pderiv j₀ : Witt K 2),
      (X i₀ : Poly K 2) • (MvPolynomial.pderiv j₀ : Witt K 2)⁆ =
      -((X i₀ : Poly K 2) • (MvPolynomial.pderiv j₀ : Witt K 2)) := by
  dsimp only
  refine ⟨fun heq => ?_, ?_⟩
  · have hval := congrArg (fun D : Witt K 2 => MvPolynomial.eval (fun _ : Fin 2 => (1 : K))
      (D (X (1 : Fin 2)))) heq
    have hij : (1 : Fin 2) ≠ 0 := by decide
    simp [Derivation.commutator_apply, smul_apply, smul_eq_mul, pderiv_X_of_ne hij] at hval
  · rw [bracket_smul_pderiv]
    simp

end NonPolyMaximalWitnessAndErrata

end Papers.arxiv_2602_19601
