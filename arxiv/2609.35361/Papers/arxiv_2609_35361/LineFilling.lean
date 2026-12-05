module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddie Illingworth, Raphael Steiner,
   "Disproof of the dominating Hadwiger conjecture", arXiv:2609.35361,
   https://arxiv.org/abs/2609.35361. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35361.SuzukiTitsGraph

import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The Line-Filling Lemma for the Suzuki--Tits Graph

This module formalizes the polynomial-method line-filling bound for the Suzuki--Tits graph
`ST_q` (`q = 2 ^ (2 * h + 1)`):

1. **Monomial multi-index counting and polynomial spaces**: `boundedDegExponents n d` of
   cardinality `Nat.choose (d + n) n`, the subspace `polySpaceLe K n d` of `n`-variable
   polynomials of total degree at most `d` with `Module.finrank K (polySpaceLe K n d) =
   Nat.choose (d + n) n`, and existence of a nonzero vanishing polynomial
   `exists_ne_zero_poly_vanishing` whenever `Y₀.card < Nat.choose (d + 4) 4`.
2. **Line restriction and univariate root counting**: `eval_eq_zero_on_suzukiTitsLine_of_card_lt`,
   showing that a four-variable polynomial of total degree at most `d` vanishing on strictly more
   than `d` points of a special line `C ∈ suzukiTitsCliques h` vanishes identically on `C`.
3. **Schwartz--Zippel root bound in `𝔽_q^4`**: `card_roots_mvPolynomial_four_le`, bounding the
   number of roots of a nonzero four-variable polynomial of total degree at most `d` by `d * q ^ 3`.
4. **Main line-filling bound**: `card_le_of_lineFilling`, showing that any line-filling sequence
   `Y 0, ..., Y k` starting from `(Y 0).card < Nat.choose (d + 4) 4` satisfies
   `(Y k).card ≤ d * q ^ 3`.
5. **Non-vacuity check at `h = 1, d = 1, k = 1`**: `nonvacuity_lineFilling_h1`.

## Main declarations

- `Papers.arxiv_2609_35361.boundedDegExponents`,
  `Papers.arxiv_2609_35361.mem_boundedDegExponents_iff`,
  `Papers.arxiv_2609_35361.card_boundedDegExponents`.
- `Papers.arxiv_2609_35361.polySpaceLe`,
  `Papers.arxiv_2609_35361.mem_polySpaceLe_iff`,
  `Papers.arxiv_2609_35361.finrank_polySpaceLe`,
  `Papers.arxiv_2609_35361.exists_ne_zero_poly_vanishing`.
- `Papers.arxiv_2609_35361.eval_eq_zero_on_suzukiTitsLine_of_card_lt`.
- `Papers.arxiv_2609_35361.card_roots_mvPolynomial_four_le`.
- `Papers.arxiv_2609_35361.card_le_of_lineFilling`.
- `Papers.arxiv_2609_35361.nonvacuity_lineFilling_h1`.

## Source correspondence

- `main.tex`, Section 2.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_35361

noncomputable section

/-! ### 1. Monomial multi-index counting and polynomial spaces -/

private lemma cons_exponent_inj {n : ℕ} {j₁ j₂ : ℕ} {β₁ β₂ : Fin n →₀ ℕ}
    (h : Finsupp.equivFunOnFinite.symm (Fin.cons j₁ (β₁ : Fin n → ℕ)) =
      Finsupp.equivFunOnFinite.symm (Fin.cons j₂ (β₂ : Fin n → ℕ))) :
    j₁ = j₂ ∧ β₁ = β₂ := by
  have hj : j₁ = j₂ := by simpa using DFunLike.congr_fun h 0
  refine ⟨hj, ?_⟩
  ext i
  simpa using DFunLike.congr_fun h i.succ

private lemma sum_cons_exponent {n : ℕ} (j : ℕ) (β : Fin n →₀ ℕ) :
    (Finsupp.equivFunOnFinite.symm (Fin.cons j (β : Fin n → ℕ))).sum (fun _ k ↦ k) =
      j + β.sum (fun _ k ↦ k) := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
    Fin.sum_univ_succ]
  simp

/-- The finite set of `n`-variable multi-indices `α : Fin n →₀ ℕ` of total degree
`α.sum (fun _ k ↦ k) ≤ d`. -/
def boundedDegExponents : (n d : ℕ) → Finset (Fin n →₀ ℕ)
  | 0, _ => {0}
  | n + 1, d =>
    (Finset.range (d + 1)).biUnion fun j ↦
      (boundedDegExponents n (d - j)).image
        (fun β : Fin n →₀ ℕ ↦ Finsupp.equivFunOnFinite.symm (Fin.cons j (β : Fin n → ℕ)))

/-- Definitional formula for `boundedDegExponents` at `n = 0`. -/
theorem boundedDegExponents_zero (d : ℕ) : boundedDegExponents 0 d = {0} := rfl

/-- Definitional recursion for `boundedDegExponents` at `n + 1`. -/
theorem boundedDegExponents_succ (n d : ℕ) :
    boundedDegExponents (n + 1) d =
      (Finset.range (d + 1)).biUnion fun j ↦
        (boundedDegExponents n (d - j)).image
          (fun β : Fin n →₀ ℕ ↦ Finsupp.equivFunOnFinite.symm (Fin.cons j (β : Fin n → ℕ))) :=
  rfl

/-- Membership characterization for `boundedDegExponents n d`. -/
@[simp]
theorem mem_boundedDegExponents_iff (n d : ℕ) (α : Fin n →₀ ℕ) :
    α ∈ boundedDegExponents n d ↔ α.sum (fun _ k ↦ k) ≤ d := by
  induction n generalizing d with
  | zero =>
    rw [boundedDegExponents_zero, Finset.mem_singleton]
    have hα : α = 0 := Subsingleton.elim α 0
    subst hα
    simp
  | succ n ih =>
    rw [boundedDegExponents_succ, Finset.mem_biUnion]
    constructor
    · rintro ⟨j, hj, hmem⟩
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨β, hβ, rfl⟩
      rw [ih] at hβ
      rw [Finset.mem_range, Nat.lt_succ_iff] at hj
      rw [sum_cons_exponent]
      omega
    · intro hsum
      refine ⟨α 0, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), ?_⟩
      · have h0 : α 0 ≤ α.sum (fun _ k ↦ k) := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
        exact h0.trans hsum
      · rw [Finset.mem_image]
        let β : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.tail α)
        have hcons : Finsupp.equivFunOnFinite.symm (Fin.cons (α 0) (β : Fin n → ℕ)) = α := by
          ext i
          cases i using Fin.cases with
          | zero => rfl
          | succ k => rfl
        refine ⟨β, (ih (d - α 0) β).mpr ?_, hcons⟩
        have hsum' := sum_cons_exponent (α 0) β
        rw [hcons] at hsum'
        omega

/-- Cardinality of `boundedDegExponents n d`: `Nat.choose (d + n) n`. -/
theorem card_boundedDegExponents (n d : ℕ) :
    (boundedDegExponents n d).card = Nat.choose (d + n) n := by
  induction n generalizing d with
  | zero => simp [boundedDegExponents_zero]
  | succ n ih =>
    rw [boundedDegExponents_succ, Finset.card_biUnion]
    · have hterm : ∀ j ∈ Finset.range (d + 1),
          ((boundedDegExponents n (d - j)).image
            (fun β : Fin n →₀ ℕ ↦
              Finsupp.equivFunOnFinite.symm (Fin.cons j (β : Fin n → ℕ)))).card =
            Nat.choose ((d - j) + n) n := by
        intro j _
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (cons_exponent_inj h).2), ih]
      rw [Finset.sum_congr rfl hterm]
      have hrefl : (∑ j ∈ Finset.range (d + 1), Nat.choose ((d - j) + n) n) =
          ∑ k ∈ Finset.range (d + 1), Nat.choose (k + n) n := by
        simpa [Nat.succ_sub_succ_eq_sub] using
          (Finset.sum_range_reflect (fun k ↦ Nat.choose (k + n) n) (d + 1))
      rw [hrefl, Nat.sum_range_add_choose d n, Nat.add_assoc d n 1]
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      rintro _ h₁ h₂
      rw [Finset.mem_image] at h₁ h₂
      rcases h₁ with ⟨β₁, _, rfl⟩
      rcases h₂ with ⟨β₂, _, hEq⟩
      exact hne (cons_exponent_inj hEq).1.symm

/-- The `K`-linear subspace of `MvPolynomial (Fin n) K` spanned by monomials of total degree
at most `d`. -/
def polySpaceLe (K : Type*) [Field K] (n d : ℕ) : Submodule K (MvPolynomial (Fin n) K) :=
  let _ : DecidableEq K := Classical.decEq K
  Submodule.span K
    ((boundedDegExponents n d).image (fun α ↦ MvPolynomial.monomial α (1 : K)))

/-- Definitional unfolding of `polySpaceLe`. -/
theorem polySpaceLe_def (K : Type*) [Field K] (n d : ℕ) :
    polySpaceLe K n d =
      let _ : DecidableEq K := Classical.decEq K
      Submodule.span K
        ((boundedDegExponents n d).image (fun α ↦ MvPolynomial.monomial α (1 : K))) := rfl

/-- Membership characterization for `polySpaceLe K n d`:
`f ∈ polySpaceLe K n d ↔ f.totalDegree ≤ d`. -/
@[simp]
theorem mem_polySpaceLe_iff (K : Type*) [Field K] (n d : ℕ) (f : MvPolynomial (Fin n) K) :
    f ∈ polySpaceLe K n d ↔ f.totalDegree ≤ d := by
  let _ : DecidableEq K := Classical.decEq K
  constructor
  · intro hf
    rw [polySpaceLe_def] at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨α, hα, rfl⟩
      exact (MvPolynomial.totalDegree_monomial_le α (1 : K)).trans
        ((mem_boundedDegExponents_iff n d α).mp hα)
    | zero => simp
    | add p q _ _ hp hq => exact (MvPolynomial.totalDegree_add p q).trans (max_le hp hq)
    | smul c p _ hp => exact (MvPolynomial.totalDegree_smul_le c p).trans hp
  · intro hf
    rw [MvPolynomial.as_sum f]
    refine Submodule.sum_mem _ fun α hα ↦ ?_
    have hsmul : MvPolynomial.monomial α (f.coeff α) =
        f.coeff α • MvPolynomial.monomial α (1 : K) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsmul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨α, (mem_boundedDegExponents_iff n d α).mpr ((MvPolynomial.le_totalDegree hα).trans hf),
      rfl⟩

/-- The `K`-dimension of `polySpaceLe K n d` equals `Nat.choose (d + n) n`. -/
theorem finrank_polySpaceLe (K : Type*) [Field K] (n d : ℕ) :
    Module.finrank K (polySpaceLe K n d) = Nat.choose (d + n) n := by
  let _ : DecidableEq K := Classical.decEq K
  let b : boundedDegExponents n d → MvPolynomial (Fin n) K :=
    fun α ↦ MvPolynomial.monomial (α : Fin n →₀ ℕ) (1 : K)
  have hb_li : LinearIndependent K b := by
    rw [linearIndependent_iff]
    intro c hc
    ext β
    have hcoeff := congrArg (fun p : MvPolynomial (Fin n) K ↦ p.coeff (β : Fin n →₀ ℕ)) hc
    rw [Finsupp.linearCombination_apply, Finsupp.sum, MvPolynomial.coeff_sum,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
    have hterm : ∀ α ∈ c.support,
        (c α • b α).coeff (β : Fin n →₀ ℕ) = if α = β then c α else 0 := by
      intro α _
      dsimp only [b]
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
      split_ifs with h1 h2 h2
      · exact mul_one _
      · exact (h2 (Subtype.ext h1)).elim
      · exact (h1 (congrArg Subtype.val h2)).elim
      · exact mul_zero _
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoeff
    split_ifs at hcoeff with hmem
    · exact hcoeff
    · exact Finsupp.notMem_support_iff.mp hmem
  have hrange : Set.range b =
      (((boundedDegExponents n d).image (fun α ↦ MvPolynomial.monomial α (1 : K)) :
        Finset (MvPolynomial (Fin n) K)) : Set (MvPolynomial (Fin n) K)) := by
    ext p
    rw [Set.mem_range, Finset.mem_coe, Finset.mem_image]
    exact ⟨fun ⟨⟨α, hα⟩, hp⟩ ↦ ⟨α, hα, hp⟩, fun ⟨α, hα, hp⟩ ↦ ⟨⟨α, hα⟩, hp⟩⟩
  change Module.finrank K
    (Submodule.span K (((boundedDegExponents n d).image
      (fun α ↦ MvPolynomial.monomial α (1 : K)) :
      Finset (MvPolynomial (Fin n) K)) : Set (MvPolynomial (Fin n) K))) = _
  rw [← hrange, finrank_span_eq_card hb_li, Fintype.card_coe, card_boundedDegExponents]

/-- Over `GaloisField 2 (2 * h + 1)`, any finite set `Y₀ ⊆ 𝔽_q^4` with
`Y₀.card < Nat.choose (d + 4) 4` admits a nonzero polynomial `f` of total degree at most `d`
vanishing on all points of `Y₀`. -/
theorem exists_ne_zero_poly_vanishing (h d : ℕ)
    (Y₀ : Finset (Fin 4 → GaloisField 2 (2 * h + 1)))
    (hY : Y₀.card < Nat.choose (d + 4) 4) :
    ∃ f : MvPolynomial (Fin 4) (GaloisField 2 (2 * h + 1)),
      f ≠ 0 ∧ f.totalDegree ≤ d ∧ ∀ y ∈ Y₀, MvPolynomial.eval y f = 0 := by
  let F := GaloisField 2 (2 * h + 1)
  let ev : polySpaceLe F 4 d →ₗ[F] (Y₀ → F) :=
    { toFun := fun f y ↦ MvPolynomial.eval (y : Fin 4 → F) (f : MvPolynomial (Fin 4) F)
      map_add' := fun f g ↦ by ext y; simp
      map_smul' := fun c f ↦ by ext y; simp }
  have hfin_dom : Module.Finite F (polySpaceLe F 4 d) := by
    let _ : DecidableEq F := Classical.decEq F
    rw [polySpaceLe_def]
    exact FiniteDimensional.span_finset F (V := MvPolynomial (Fin 4) F) _
  have hfin_cod : Module.Finite F (Y₀ → F) := FiniteDimensional.finiteDimensional_pi F
  have hlt : Module.finrank F (Y₀ → F) < Module.finrank F (polySpaceLe F 4 d) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, finrank_polySpaceLe]
    exact hY
  have hnot_inj : ¬ Function.Injective ev := by
    intro hinj
    exact (not_le_of_gt hlt) ((finrank_le_iff_exists_linearMap).mpr ⟨ev, hinj⟩)
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨f, hfev, hf0⟩
  refine ⟨(f : MvPolynomial (Fin 4) F), Subtype.coe_ne_coe.mpr hf0,
    (mem_polySpaceLe_iff F 4 d _).mp f.2, fun y hy ↦ ?_⟩
  exact congrFun hfev ⟨y, hy⟩

/-! ### 2. Line restriction and univariate root counting -/

/-- If `f` is a four-variable polynomial over `GaloisField 2 (2 * h + 1)` of total degree at most
`d` that vanishes on `Y` and `d < (C ∩ Y).card` for some clique `C ∈ suzukiTitsCliques h`, then
`f` vanishes on every point of `C`. -/
theorem eval_eq_zero_on_suzukiTitsLine_of_card_lt (h d : ℕ)
    [DecidableEq (Fin 4 → GaloisField 2 (2 * h + 1))]
    {f : MvPolynomial (Fin 4) (GaloisField 2 (2 * h + 1))}
    (hf : f.totalDegree ≤ d)
    {C : Finset (Fin 4 → GaloisField 2 (2 * h + 1))} (hC : C ∈ suzukiTitsCliques h)
    {Y : Finset (Fin 4 → GaloisField 2 (2 * h + 1))}
    (hcard : d < (C ∩ Y).card)
    (hY : ∀ y ∈ Y, MvPolynomial.eval y f = 0) :
    ∀ x ∈ C, MvPolynomial.eval x f = 0 := by
  let F := GaloisField 2 (2 * h + 1)
  rcases (mem_suzukiTitsCliques_iff h C).mp hC with ⟨x₀, v₀, hv₀_mem, rfl⟩
  have hv₀ : v₀ ≠ 0 := ne_zero_of_mem_suzukiTitsDirections hv₀_mem
  let g : Polynomial F :=
    MvPolynomial.eval₂ Polynomial.C
      (fun j ↦ Polynomial.C (x₀ j) + Polynomial.C (v₀ j) * Polynomial.X) f
  have hg_deg : g.natDegree ≤ d := by
    dsimp only [g]
    rw [MvPolynomial.eval₂_eq]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun α hα ↦ ?_
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hterm : ∀ j ∈ α.support,
        ((Polynomial.C (x₀ j) + Polynomial.C (v₀ j) * Polynomial.X) ^ α j).natDegree ≤ α j := by
      intro j _
      refine (Polynomial.natDegree_pow_le).trans ?_
      have hlin : (Polynomial.C (x₀ j) + Polynomial.C (v₀ j) * Polynomial.X).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        refine (Polynomial.natDegree_mul_le).trans ?_
        simp
      simpa using Nat.mul_le_mul_left (α j) hlin
    exact (Finset.sum_le_sum hterm).trans ((MvPolynomial.le_totalDegree hα).trans hf)
  have hg_eval : ∀ t : F, g.eval t = MvPolynomial.eval (x₀ + t • v₀) f := by
    intro t
    dsimp only [g]
    rw [← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
    have hcomp : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id F := by
      ext a
      simp
    rw [hcomp]
    refine MvPolynomial.eval₂_congr _ _ _ fun _ _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hg_zero : g = 0 := by
    by_contra hg_ne
    let _ : Fintype F := Fintype.ofFinite F
    let _ : DecidableEq F := Classical.decEq F
    let lineMap : F → (Fin 4 → F) := fun t ↦ x₀ + t • v₀
    have hline_inj : Function.Injective lineMap := fun t₁ t₂ ht ↦
      sub_eq_zero.mp ((smul_eq_zero.mp (by
        rw [sub_smul, sub_eq_zero]
        exact add_left_cancel ht)).resolve_right hv₀)
    let T : Finset F := Finset.univ.filter (fun t : F ↦ lineMap t ∈ suzukiTitsLine h x₀ v₀ ∩ Y)
    have himg : T.image lineMap = suzukiTitsLine h x₀ v₀ ∩ Y := by
      ext y
      simp only [Finset.mem_image, Finset.mem_inter, mem_suzukiTitsLine_iff, T, lineMap]
      constructor
      · rintro ⟨t, ht, rfl⟩
        rw [Finset.mem_filter] at ht
        exact ht.2
      · rintro ⟨⟨t, rfl⟩, hyY⟩
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ⟨⟨t, rfl⟩, hyY⟩⟩, rfl⟩
    have hT_sub : T.val ⊆ g.roots := by
      intro t ht
      have ht' : t ∈ T := ht
      rw [Finset.mem_filter] at ht'
      rw [Polynomial.mem_roots hg_ne, Polynomial.IsRoot.def, hg_eval]
      exact hY (lineMap t) (Finset.mem_inter.mp ht'.2).2
    have hT_le : T.card ≤ d := (Polynomial.card_le_degree_of_subset_roots hT_sub).trans hg_deg
    have hcard_eq : T.card = (suzukiTitsLine h x₀ v₀ ∩ Y).card := by
      rw [← himg, Finset.card_image_of_injective T hline_inj]
    omega
  intro x hx
  rcases (mem_suzukiTitsLine_iff h x₀ v₀ x).mp hx with ⟨t, rfl⟩
  rw [← hg_eval t, hg_zero, Polynomial.eval_zero]

/-! ### 3. Schwartz--Zippel root bound in `𝔽_q^4` -/

/-- Any nonzero four-variable polynomial `f` over `GaloisField 2 (2 * h + 1)` of total degree
at most `d` has at most `d * (2 ^ (2 * h + 1)) ^ 3` roots in `𝔽_q^4`. -/
theorem card_roots_mvPolynomial_four_le (h d : ℕ)
    {f : MvPolynomial (Fin 4) (GaloisField 2 (2 * h + 1))}
    (hf : f ≠ 0) (hd : f.totalDegree ≤ d)
    [Fintype (Fin 4 → GaloisField 2 (2 * h + 1))]
    [DecidablePred fun x : Fin 4 → GaloisField 2 (2 * h + 1) ↦
      MvPolynomial.eval x f = 0] :
    (Finset.univ.filter fun x : Fin 4 → GaloisField 2 (2 * h + 1) ↦
      MvPolynomial.eval x f = 0).card ≤ d * (2 ^ (2 * h + 1)) ^ 3 := by
  let F := GaloisField 2 (2 * h + 1)
  rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
  let _ : Fintype F := Fintype.ofFinite F
  let _ : DecidableEq F := Classical.decEq F
  have hsz := MvPolynomial.schwartz_zippel_totalDegree (R := F) hf (Finset.univ : Finset F)
  let S := (Fintype.piFinset fun _ : Fin 4 ↦ (Finset.univ : Finset F)).filter
    fun x : Fin 4 → F ↦ MvPolynomial.eval x f = 0
  have hpi : S.card = Nat.card {x : Fin 4 → F // MvPolynomial.eval x f = 0} := by
    rw [← Fintype.card_coe S, Fintype.card_eq_nat_card]
    refine Nat.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩
        invFun := fun ⟨x, hx⟩ ↦
          ⟨x, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_univ _, hx⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hFq_card : (Finset.univ : Finset F).card = 2 ^ (2 * h + 1) := by
    rw [Finset.card_univ]
    exact Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 (2 * h + 1) (by omega))
  let q : ℕ := 2 ^ (2 * h + 1)
  rw [hpi, hFq_card] at hsz
  have hq_pos : 0 < q := Nat.two_pow_pos (2 * h + 1)
  have hq_ne : (q : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hq4_pos : (0 : ℚ≥0) < (q : ℚ≥0) ^ 4 := pow_pos (Nat.cast_pos.mpr hq_pos) 4
  have hmul : (Nat.card {x : Fin 4 → F // MvPolynomial.eval x f = 0} : ℚ≥0) ≤
      ((f.totalDegree : ℚ≥0) / (q : ℚ≥0)) * (q : ℚ≥0) ^ 4 :=
    (div_le_iff₀ hq4_pos).mp hsz
  have hrhs : ((f.totalDegree : ℚ≥0) / (q : ℚ≥0)) * (q : ℚ≥0) ^ 4 =
      (f.totalDegree : ℚ≥0) * (q : ℚ≥0) ^ 3 := by
    rw [show (q : ℚ≥0) ^ 4 = (q : ℚ≥0) * (q : ℚ≥0) ^ 3 by ring,
      ← mul_assoc, div_mul_cancel₀ _ hq_ne]
  rw [hrhs] at hmul
  have hc_le : Nat.card {x : Fin 4 → F // MvPolynomial.eval x f = 0} ≤
      f.totalDegree * q ^ 3 := by exact_mod_cast hmul
  exact hc_le.trans (Nat.mul_le_mul_right (q ^ 3) hd)

/-! ### 4. The line-filling lemma -/

/-- **Line-filling lemma**: if `d > 0` and `Y : Fin (k + 1) → Finset (𝔽_q^4)`
(`q = 2 ^ (2 * h + 1)`) satisfies `Y (i + 1) = Y i` or `Y (i + 1) ⊆ Y i ∪ C` for some
`C ∈ suzukiTitsCliques h` with `d < (C ∩ Y i).card` at each step, and
`(Y 0).card < Nat.choose (d + 4) 4`, then `(Y k).card ≤ d * q ^ 3`. -/
theorem card_le_of_lineFilling (h d k : ℕ) (hd : 0 < d)
    [DecidableEq (Fin 4 → GaloisField 2 (2 * h + 1))]
    (Y : Fin (k + 1) → Finset (Fin 4 → GaloisField 2 (2 * h + 1)))
    (hstep : ∀ i : Fin k, Y i.succ = Y i.castSucc ∨
      ∃ C ∈ suzukiTitsCliques h,
        Y i.succ ⊆ Y i.castSucc ∪ C ∧ d < (C ∩ Y i.castSucc).card)
    (hY0 : (Y 0).card < Nat.choose (d + 4) 4) :
    (Y ⟨k, Nat.lt_succ_self k⟩).card ≤ d * (2 ^ (2 * h + 1)) ^ 3 := by
  let F := GaloisField 2 (2 * h + 1)
  obtain ⟨f, hf0, hfd, hfY0⟩ := exists_ne_zero_poly_vanishing h d (Y 0) hY0
  have hvanish : ∀ (m : ℕ) (hm : m ≤ k),
      ∀ y ∈ Y ⟨m, Nat.lt_succ_of_le hm⟩, MvPolynomial.eval y f = 0 := by
    intro m
    induction m with
    | zero =>
      intro _ y hy
      exact hfY0 y hy
    | succ m ih =>
      intro hm y hy
      have ihm := ih (Nat.le_of_succ_le hm)
      let i : Fin k := ⟨m, hm⟩
      rcases hstep i with heq | ⟨C, hC, hsub, hcard⟩
      · change y ∈ Y i.succ at hy
        rw [heq] at hy
        exact ihm y hy
      · have hfC := eval_eq_zero_on_suzukiTitsLine_of_card_lt h d hfd hC hcard ihm
        rcases Finset.mem_union.mp (hsub hy) with hyY | hyC
        · exact ihm y hyY
        · exact hfC y hyC
  have hfYk : ∀ y ∈ Y ⟨k, Nat.lt_succ_self k⟩, MvPolynomial.eval y f = 0 :=
    hvanish k le_rfl
  rcases Nat.eq_zero_or_pos f.totalDegree with hdeg0 | _
  · obtain ⟨c, rfl⟩ : ∃ c : F, f = MvPolynomial.C c :=
      ⟨f.coeff 0, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0⟩
    have hc : c ≠ 0 := fun hc0 ↦ hf0 (by rw [hc0, map_zero])
    have hempty : Y ⟨k, Nat.lt_succ_self k⟩ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      have hev := hfYk y hy
      rw [MvPolynomial.eval_C] at hev
      exact hc hev
    rw [hempty, Finset.card_empty]
    exact Nat.le_trans (Nat.zero_le _) (Nat.mul_le_mul_right ((2 ^ (2 * h + 1)) ^ 3) hd)
  · let _ : Fintype F := Fintype.ofFinite F
    let _ : DecidableEq F := Classical.decEq F
    have hsub : Y ⟨k, Nat.lt_succ_self k⟩ ⊆
        Finset.univ.filter (fun x : Fin 4 → F ↦ MvPolynomial.eval x f = 0) := fun y hy ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, hfYk y hy⟩
    exact (Finset.card_le_card hsub).trans (card_roots_mvPolynomial_four_le h d hf0 hfd)

/-! ### 5. Non-vacuity check at `h = 1, d = 1, k = 1` -/

/-- Non-vacuity check at `h = 1` (`q = 8`), `d = 1`, `k = 1`: starting from `Y₀ = {0, e4}` of
cardinality `2 < Nat.choose 5 4 = 5` on the special clique `C₀ = suzukiTitsLine 1 0 e4`, one
line-filling step produces `Y₁ = C₀` of cardinality `8 ≤ 1 * 8 ^ 3 = 512`. -/
theorem nonvacuity_lineFilling_h1 :
    let F := GaloisField 2 (2 * 1 + 1)
    let _ : DecidableEq F := Classical.decEq F
    let C₀ : Finset (Fin 4 → F) := suzukiTitsLine 1 0 e4
    let Y₀ : Finset (Fin 4 → F) := {0, e4}
    let Y : Fin (1 + 1) → Finset (Fin 4 → F) := ![Y₀, C₀]
    C₀ ∈ suzukiTitsCliques 1 ∧
      Y₀.card = 2 ∧
      Y₀.card < Nat.choose (1 + 4) 4 ∧
      (∀ i : Fin 1, Y i.succ = Y i.castSucc ∨
        ∃ C ∈ suzukiTitsCliques 1,
          Y i.succ ⊆ Y i.castSucc ∪ C ∧ 1 < (C ∩ Y i.castSucc).card) ∧
      (Y ⟨1, Nat.lt_succ_self 1⟩).card = 8 ∧
      (Y ⟨1, Nat.lt_succ_self 1⟩).card ≤ 1 * (2 ^ (2 * 1 + 1)) ^ 3 := by
  intro F _ C₀ Y₀ Y
  have hC₀ : C₀ ∈ suzukiTitsCliques 1 :=
    (mem_suzukiTitsCliques_iff 1 C₀).mpr ⟨0, e4, e4_mem_suzukiTitsDirections 1, rfl⟩
  have hY₀_card : Y₀.card = 2 := Finset.card_pair e4_ne_zero.symm
  have hY₀_lt : (Y 0).card < Nat.choose (1 + 4) 4 := by
    change Y₀.card < Nat.choose (1 + 4) 4
    rw [hY₀_card]
    decide
  have hY₀_sub : Y₀ ⊆ C₀ := by
    intro x hx
    simp only [Y₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact self_mem_suzukiTitsLine 1 0 e4
    · exact (mem_suzukiTitsLine_iff 1 0 e4 e4).mpr ⟨1, by simp⟩
  have hstep : ∀ i : Fin 1, Y i.succ = Y i.castSucc ∨
      ∃ C ∈ suzukiTitsCliques 1,
        Y i.succ ⊆ Y i.castSucc ∪ C ∧ 1 < (C ∩ Y i.castSucc).card := by
    rw [Fin.forall_fin_one]
    refine Or.inr ⟨C₀, hC₀, Finset.subset_union_right, ?_⟩
    change 1 < (C₀ ∩ Y₀).card
    rw [Finset.inter_eq_right.mpr hY₀_sub, hY₀_card]
    decide
  have hY1_card : (Y ⟨1, Nat.lt_succ_self 1⟩).card = 8 := by
    change C₀.card = 8
    rw [card_of_mem_suzukiTitsCliques 1 hC₀]
    norm_num
  exact ⟨hC₀, hY₀_card, hY₀_lt, hstep, hY1_card,
    card_le_of_lineFilling 1 1 1 Nat.one_pos Y hstep hY₀_lt⟩

end

end Papers.arxiv_2609_35361
