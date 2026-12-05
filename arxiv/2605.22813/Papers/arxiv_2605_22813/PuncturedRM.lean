module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esty Kelman, Uri Meir, Kai Zhe Zheng,
   "Optimal Testing of Reed-Muller Codes with an Online Adversary", arXiv:2605.22813,
   https://arxiv.org/abs/2605.22813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Code.ReedMuller
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2605_22813.Defs
public import Papers.arxiv_2605_22813.LexCompression

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dimension of Punctured Reed–Muller Codes (Section 6.3, Lemma 6.6)

This module formalizes **Lemma 6.6** (Golovnev–Guruswami–Håstad–Noh–Yuen 2024, Corollary 1.4;
`main.tex:1483-1489, 1495`) of `arXiv:2605.22813` and explicit cardinality bounds on
$M_q^n(k)_{\le d}$:

## Main definitions

* `rmRestrictMap`: linear restriction map $\mathrm{RM}[n, q, d] \to (S \to \mathbb{F}_q)$.

## Main results

* `puncturedRM_finrank_ge` and `puncturedRM_evalSpan_finrank_ge`: **Lemma 6.6**
  (`golovnevGHNY2024`, Cor. 1.4; `main.tex:1483-1488`) — for every subset
  $S \subseteq \mathbb{F}_q^n$, the dimension of the punctured Reed–Muller code
  $\mathrm{RM}[n, q, d]|_S$ (equivalently, the subspace spanned by
  $\{(f(x))_{f \in \mathrm{RM}[n, q, d]} \mid x \in S\}$) is at least $|M_q^n(|S|)_{\le d}|$.
* `card_lexInitialSegmentDeg_pow_of_le`: exact binomial formula
  $|M_q^n(q^r)_{\le d}| = \binom{r + d}{d}$ when $d \le q - 1$ and $r \le n$.
* `counterexample_lexInitialSegmentDeg_eq_choose`: compiling counterexample at $q = d = r = 2$
  showing that the boundary $d \le q$ stated in `main.tex:1489` strictly requires $d \le q - 1$.
* `pow_div_le_card_lexInitialSegmentDeg`: universal explicit lower bound
  $(\lfloor \log_q t \rfloor / d)^d \le |M_q^n(t)_{\le d}|$ for all $q \ge 2$, $d \ge 1$,
  $1 \le t \le q^n$ (`main.tex:1495`).
-/

public section

namespace Papers.arxiv_2605_22813

open Finset MvPolynomial

section Lemma66

variable {F : Type*} [Field F] [Fintype F]

/-- Degree-graded lexicographic rank of a reduced exponent `α : Fin n → Fin q` (sorted first by
total degree `∑ i, (α i).val`, breaking ties by `lexIndex q α`). -/
private def gradedLexRank {q n : ℕ} (α : Fin n → Fin q) : ℕ :=
  (∑ i : Fin n, (α i).val) * q ^ n + lexIndex q α

private theorem gradedLexRank_injective {q n : ℕ} :
    Function.Injective (gradedLexRank (q := q) (n := n)) := by
  intro α β h
  unfold gradedLexRank at h
  have hα := lexIndex_lt_pow α
  have hβ := lexIndex_lt_pow β
  have hidx : lexIndex q α = lexIndex q β := by
    have hq : 0 < q ^ n := lt_of_le_of_lt (Nat.zero_le _) hα
    have h1 := congrArg (· % q ^ n) h
    simpa [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt hα, Nat.mod_eq_of_lt hβ] using h1
  exact lexIndex_injective hidx

private theorem gradedLexRank_lt_of_deg_lt {q n : ℕ} {α β : Fin n → Fin q}
    (hlt : ∑ i : Fin n, (α i).val < ∑ i : Fin n, (β i).val) :
    gradedLexRank α < gradedLexRank β := by
  unfold gradedLexRank
  have hα := lexIndex_lt_pow α
  have hstep : (∑ i : Fin n, (α i).val) * q ^ n + q ^ n ≤ (∑ i : Fin n, (β i).val) * q ^ n := by
    have : ((∑ i : Fin n, (α i).val) + 1) * q ^ n ≤ (∑ i : Fin n, (β i).val) * q ^ n :=
      Nat.mul_le_mul_right _ hlt
    linarith
  omega

/-- Evaluation of the reduced monomial `∏ i, x_i ^ (α i).val` on a subset `S ⊆ F^n`. -/
private def monEval {n : ℕ} (S : Finset (Fin n → F)) (α : Fin n → Fin (Fintype.card F)) :
    (S → F) :=
  fun x ↦ ∏ i : Fin n, x.1 i ^ (α i).val

/-- Reduced monomial `∏ i, X_i ^ (α i).val` as an `MvPolynomial (Fin n) F`. -/
private noncomputable def monPoly {n : ℕ} (α : Fin n → Fin (Fintype.card F)) :
    MvPolynomial (Fin n) F :=
  ∏ i : Fin n, MvPolynomial.X i ^ (α i).val

private theorem eval_monPoly {n : ℕ} (α : Fin n → Fin (Fintype.card F)) (x : Fin n → F) :
    MvPolynomial.eval x (monPoly α) = ∏ i : Fin n, x i ^ (α i).val := by
  unfold monPoly
  simp

private theorem totalDegree_monPoly_le {n : ℕ} (α : Fin n → Fin (Fintype.card F)) :
    (monPoly α).totalDegree ≤ ∑ i : Fin n, (α i).val := by
  unfold monPoly
  have hgen : ∀ T : Finset (Fin n),
      (∏ i ∈ T, MvPolynomial.X (R := F) i ^ (α i).val).totalDegree ≤ ∑ i ∈ T, (α i).val := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      calc
        (MvPolynomial.X (R := F) a ^ (α a).val * ∏ i ∈ s, MvPolynomial.X (R :=
          F) i ^ (α i).val).totalDegree
          ≤ (MvPolynomial.X (R := F) a ^ (α a).val).totalDegree +
              (∏ i ∈ s, MvPolynomial.X (R := F) i ^ (α i).val).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ (α a).val + ∑ i ∈ s, (α i).val := by
            refine Nat.add_le_add ?_ ih
            exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
  exact hgen Finset.univ

/-- Exponent reduction modulo `q - 1` sending `0 ↦ 0` and `e ≥ 1` to `1 + (e - 1) % (q - 1) < q`. -/
private def redExp (q e : ℕ) : ℕ :=
  if e = 0 then 0 else 1 + (e - 1) % (q - 1)

private theorem redExp_lt {q : ℕ} (hq : 2 ≤ q) (e : ℕ) : redExp q e < q := by
  unfold redExp
  split_ifs with h
  · omega
  · have := Nat.mod_lt (e - 1) (by omega : 0 < q - 1); omega

private theorem redExp_le (q e : ℕ) : redExp q e ≤ e := by
  unfold redExp
  split_ifs with h
  · omega
  · have := Nat.mod_le (e - 1) (q - 1); omega

private theorem redExp_lt_of_ge {q e : ℕ} (hq : 2 ≤ q) (he : q ≤ e) : redExp q e < e :=
  lt_of_lt_of_le (redExp_lt hq e) he

private theorem redExp_eq_of_lt {q e : ℕ} (he : e < q) : redExp q e = e := by
  unfold redExp
  split_ifs with h
  · omega
  · rw [Nat.mod_eq_of_lt (by omega : e - 1 < q - 1)]; omega

private theorem pow_redExp_eq (x : F) (e : ℕ) :
    x ^ redExp (Fintype.card F) e = x ^ e := by
  unfold redExp
  split_ifs with h
  · subst h; rfl
  · by_cases hx : x = 0
    · subst hx; rw [zero_pow (by omega), zero_pow h]
    · have hq := card_field_ge_two F
      have hfermat : x ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one x hx
      have hdiv := Nat.div_add_mod (e - 1) (Fintype.card F - 1)
      have he : e = (1 + (e - 1) % (Fintype.card F - 1)) +
          (Fintype.card F - 1) * ((e - 1) / (Fintype.card F - 1)) := by omega
      conv_rhs => rw [he, pow_add, pow_mul, hfermat, one_pow, mul_one]

/-- Every reduced monomial `∏ i, x_i ^ e_i` equals `monEval S β` for a reduced exponent `β`
with `∑ (β i).val ≤ ∑ e_i` (strictly `<` if some `e_i ≥ q`). -/
private theorem prod_pow_eq_monEval {n : ℕ} (S : Finset (Fin n → F)) (e : Fin n → ℕ) :
    let β : Fin n → Fin (Fintype.card F) :=
      fun i ↦ ⟨redExp (Fintype.card F) (e i), redExp_lt (card_field_ge_two F) (e i)⟩
    (fun x : S ↦ ∏ i : Fin n, x.1 i ^ e i) = monEval S β ∧
      (∑ i : Fin n, (β i).val ≤ ∑ i : Fin n, e i) ∧
      ((∃ i : Fin n, Fintype.card F ≤ e i) → ∑ i : Fin n, (β i).val < ∑ i : Fin n, e i) := by
  intro β
  refine ⟨funext fun x ↦ Finset.prod_congr rfl fun i _ ↦ (pow_redExp_eq (x.1 i) (e i)).symm,
    Finset.sum_le_sum fun i _ ↦ redExp_le (Fintype.card F) (e i), ?_⟩
  rintro ⟨i₀, hi₀⟩
  exact Finset.sum_lt_sum (fun i _ ↦ redExp_le (Fintype.card F) (e i))
    ⟨i₀, Finset.mem_univ _, redExp_lt_of_ge (card_field_ge_two F) hi₀⟩

/-- Lagrange interpolation: the reduced monomials `monEval S α` span all of `S → F`. -/
private theorem span_monEval_eq_top {n : ℕ} (S : Finset (Fin n → F)) :
    Submodule.span F (Set.range (monEval S)) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro f _
  -- Represent `f` as a linear combination of indicator functions `δ_a`, each a polynomial
  -- `∏ i, (1 - (X_i - a_i)^(q - 1))`!
  have hind : ∀ a : S, (fun x : S ↦ if x = a then (1 : F) else 0) ∈
      Submodule.span F (Set.range (monEval S)) := by
    intro a
    let P : MvPolynomial (Fin n) F :=
      ∏ i : Fin n, (1 - (MvPolynomial.X i - MvPolynomial.C (a.1 i)) ^ (Fintype.card F - 1))
    have hPeval : (fun x : S ↦ MvPolynomial.eval x.1 P) = fun x : S ↦ if x = a then 1 else 0 := by
      ext x
      simp only [P, map_prod, map_sub, map_one, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C]
      by_cases hxa : x = a
      · subst hxa
        simp only [↓reduceIte]
        refine Finset.prod_eq_one fun i _ ↦ ?_
        have hq := card_field_ge_two F
        rw [sub_self, zero_pow (by omega), sub_zero]
      · have hne : x.1 ≠ a.1 := fun h ↦ hxa (Subtype.ext h)
        obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, x.1 i ≠ a.1 i := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        simp only [hxa, ↓reduceIte]
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        rw [FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr hi₀), sub_self]
    rw [← hPeval]
    have hsum : (fun x : S ↦ MvPolynomial.eval x.1 P) =
        ∑ m ∈ P.support, P.coeff m • (fun x : S ↦ ∏ i : Fin n, x.1 i ^ m i) := by
      ext x
      conv_lhs => rw [P.as_sum]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, MvPolynomial.eval_monomial]
      congr 1
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    rw [hsum]
    refine Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ ?_
    have hred := (prod_pow_eq_monEval S (fun i ↦ m i)).1
    rw [hred]
    exact Submodule.subset_span ⟨_, rfl⟩
  have hf_eq : f = ∑ a : S, f a • (fun x : S ↦ if x = a then (1 : F) else 0) := by
    ext x; simp [Finset.sum_apply]
  rw [hf_eq]
  exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (hind a)

end Lemma66

/-- Restriction linear map `RM[n, q, d] →ₗ[F] (S → F)`. -/
@[expose] def rmRestrictMap (F : Type*) [Field F] {n d : ℕ} (S : Finset (Fin n → F)) :
    Cslib.Code.reedMuller F n d →ₗ[F] (S → F) where
  toFun f := fun x ↦ f.1 x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rmRestrictMap_apply (F : Type*) [Field F] {n d : ℕ} (S : Finset (Fin n → F))
    (f : Cslib.Code.reedMuller F n d) (x : S) :
    rmRestrictMap F S f x = f.1 x.1 := rfl

section Lemma66

variable {F : Type*} [Field F] [Fintype F]

/-- Greedy-pivot down-set theorem: for any `S : Finset (Fin n → F)`, there exists a down-set
`Δ ⊆ {0, ..., q-1}^n` with `Δ.card = S.card` such that for EVERY `d : ℕ`,
`(Δ.filter (∑ i, (α i).val ≤ d)).card = Module.finrank F (LinearMap.range (rmRestrictMap F S))`. -/
private theorem exists_downSet_finrank_eq {n : ℕ} (S : Finset (Fin n → F)) :
    ∃ Δ : Finset (Fin n → Fin (Fintype.card F)),
      IsDownSet Δ ∧ Δ.card = S.card ∧
        ∀ d : ℕ, (Δ.filter fun α ↦ ∑ i : Fin n, (α i).val ≤ d).card =
          Module.finrank F (LinearMap.range (rmRestrictMap F (d := d) S)) := by
  classical
  let q := Fintype.card F
  have hq := card_field_ge_two F
  -- Define the greedy-pivot set `Δ` under `gradedLexRank`:
  -- `α ∈ Δ ↔ monEval S α ∉ span {monEval S β | gradedLexRank β < gradedLexRank α}`!
  let prevSpan (α : Fin n → Fin q) : Submodule F (S → F) :=
    Submodule.span F ((Finset.univ.filter fun β ↦ gradedLexRank β < gradedLexRank α).image
      (monEval S) : Set (S → F))
  let Δ : Finset (Fin n → Fin q) := Finset.univ.filter fun α ↦ monEval S α ∉ prevSpan α
  -- 1. Linear independence of `monEval S` on `Δ` (and on every prefix `{α ∈ Δ | rank α < R}`)
  have hLI_prefix : ∀ T : Finset (Fin n → Fin q), T ⊆ Δ →
      LinearIndependent F (fun α : T ↦ monEval S α.1) := by
    intro T hT
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    let Supp := Finset.univ.filter fun α : T ↦ c α ≠ 0
    have hSupp_ne : Supp.Nonempty := by
      obtain ⟨α, hα⟩ := hne; exact ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩⟩
    let rkImg := Supp.image fun α : T ↦ gradedLexRank α.1
    obtain ⟨α₀, hα₀Supp, hα₀_max⟩ := Finset.mem_image.mp
      (Finset.max'_mem rkImg (hSupp_ne.image _))
    have hcα₀ : c α₀ ≠ 0 := (Finset.mem_filter.mp hα₀Supp).2
    have hα₀_in_Δ : α₀.1 ∈ Δ := hT α₀.2
    have hnot_span : monEval S α₀.1 ∉ prevSpan α₀.1 := (Finset.mem_filter.mp hα₀_in_Δ).2
    apply hnot_span
    have hcomb : monEval S α₀.1 =
        ∑ β ∈ Supp.erase α₀, (-(c α₀)⁻¹ * c β) • monEval S β.1 := by
      have hsum0 : ∑ β ∈ Supp, c β • monEval S β.1 = 0 := by
        rw [← hc]
        refine Finset.sum_subset (Finset.subset_univ _) fun β _ hβ ↦ ?_
        have hc0 : c β = 0 := by
          by_contra h; exact hβ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hc0]
      rw [← Finset.add_sum_erase _ _ hα₀Supp] at hsum0
      have h1 : c α₀ • monEval S α₀.1 = -(∑ β ∈ Supp.erase α₀, c β • monEval S β.1) :=
        eq_neg_of_add_eq_zero_left hsum0
      have h2 := congrArg ((c α₀)⁻¹ • ·) h1
      rw [inv_smul_smul₀ hcα₀, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
      rw [h2]
      refine Finset.sum_congr rfl fun β _ ↦ by rw [smul_smul, neg_mul, neg_smul]
    rw [hcomb]
    refine Submodule.sum_mem _ fun β hβ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hβSupp : β ∈ Supp := Finset.mem_of_mem_erase hβ
    have hβne : β ≠ α₀ := (Finset.mem_erase.mp hβ).1
    have hle : gradedLexRank β.1 ≤ gradedLexRank α₀.1 := by
      rw [hα₀_max]
      exact Finset.le_max' rkImg _ (Finset.mem_image.mpr ⟨β, hβSupp, rfl⟩)
    have hlt : gradedLexRank β.1 < gradedLexRank α₀.1 :=
      lt_of_le_of_ne hle fun h ↦ hβne (Subtype.ext (gradedLexRank_injective h))
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨β.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
  -- 2. Spanning property: for EVERY `R : ℕ`, `{monEval S α | α ∈ Δ ∧ rank α < R}` spans
  --    `{monEval S β | rank β < R}`!
  have hspan_prefix : ∀ (R : ℕ) (β : Fin n → Fin q), gradedLexRank β < R →
      monEval S β ∈ Submodule.span F
        (((Δ.filter fun α ↦ gradedLexRank α < R).image (monEval S)) : Set (S → F)) := by
    intro R
    induction R using Nat.strong_induction_on with
    | ind R ihR =>
      intro β hβR
      by_cases hβΔ : β ∈ Δ
      · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨β, Finset.mem_filter.mpr ⟨hβΔ, hβR⟩, rfl⟩))
      · have hin : monEval S β ∈ prevSpan β := by
          by_contra hnot
          exact hβΔ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
        have hsub : prevSpan β ≤ Submodule.span F
            (((Δ.filter fun α ↦ gradedLexRank α < R).image (monEval S)) : Set (S → F)) := by
          rw [Submodule.span_le]
          intro v hv
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
          have hγlt : gradedLexRank γ < gradedLexRank β := (Finset.mem_filter.mp hγ).2
          have hih := ihR (gradedLexRank β) hβR γ hγlt
          refine Submodule.span_mono (fun w hw ↦ ?_) hih
          obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
          rw [Finset.mem_filter] at hα
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨α, Finset.mem_filter.mpr ⟨hα.1, lt_trans hα.2 hβR⟩, rfl⟩)
        exact hsub hin
  -- 3. `Δ` is a down-set!
  have hΔ_down : IsDownSet Δ := by
    intro α hα β hβα
    by_contra hβ_not
    have hβ_in : monEval S β ∈ prevSpan β := by
      by_contra hnot; exact hβ_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
    -- Write `monEval S β = ∑_{γ < β} c_γ • monEval S γ`
    dsimp only [prevSpan] at hβ_in
    rw [Finset.coe_image, Finsupp.mem_span_image_iff_linearCombination] at hβ_in
    obtain ⟨l, hl_supp, hl_eq⟩ := hβ_in
    -- Multiply pointwise by `∏ i, x_i ^ ((α i).val - (β i).val)`!
    let diff : Fin n → ℕ := fun i ↦ (α i).val - (β i).val
    have hα_prod : monEval S α = fun x : S ↦ (∏ i : Fin n, x.1 i ^ diff i) * monEval S β x := by
      ext x
      simp only [monEval, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← pow_add, Nat.sub_add_cancel (hβα i)]
    have hα_in : monEval S α ∈ prevSpan α := by
      rw [hα_prod, ← hl_eq]
      have hexp : (fun x : S ↦ (∏ i : Fin n, x.1 i ^ diff i) *
            (Finsupp.linearCombination F (monEval S) l) x) =
          ∑ γ ∈ l.support, l γ • (fun x : S ↦ ∏ i : Fin n, x.1 i ^ (diff i + (γ i).val)) := by
        ext x
        rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Finset.mul_sum,
          Finset.sum_apply]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, monEval]
        rw [mul_left_comm, ← Finset.prod_mul_distrib]
        congr 1
        exact Finset.prod_congr rfl fun i _ ↦ (pow_add _ _ _).symm
      rw [hexp]
      refine Submodule.sum_mem _ fun γ hγ ↦ Submodule.smul_mem _ _ ?_
      have hγlt : gradedLexRank γ < gradedLexRank β :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp (hl_supp hγ))).2
      have hred := prod_pow_eq_monEval S (fun i ↦ diff i + (γ i).val)
      set δ : Fin n → Fin q :=
        fun i ↦ ⟨redExp q (diff i + (γ i).val), redExp_lt hq (diff i + (γ i).val)⟩
      rw [hred.1]
      refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨δ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩))
      -- Prove `gradedLexRank δ < gradedLexRank α`!
      have hdeg_add : ∑ i : Fin n, (diff i + (γ i).val) =
          (∑ i : Fin n, (α i).val) - (∑ i : Fin n, (β i).val) + ∑ i : Fin n, (γ i).val := by
        rw [Finset.sum_add_distrib]
        have hsub : ∑ i : Fin n, diff i + ∑ i : Fin n, (β i).val = ∑ i : Fin n, (α i).val := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hβα i)
        omega
      have hdeg_γ_le_β : ∑ i : Fin n, (γ i).val ≤ ∑ i : Fin n, (β i).val := by
        by_contra hgt
        push Not at hgt
        exact absurd hγlt (not_lt.mpr (gradedLexRank_lt_of_deg_lt hgt).le)
      by_cases hdeg_lt : ∑ i : Fin n, (γ i).val < ∑ i : Fin n, (β i).val
      · refine gradedLexRank_lt_of_deg_lt ?_
        have hle := hred.2.1
        have hle_sum : ∑ i : Fin n, (β i).val ≤ ∑ i : Fin n, (α i).val :=
          Finset.sum_le_sum fun i _ ↦ hβα i
        omega
      · have hdeg_eq : ∑ i : Fin n, (γ i).val = ∑ i : Fin n, (β i).val := by omega
        by_cases hover : ∃ i : Fin n, q ≤ diff i + (γ i).val
        · refine gradedLexRank_lt_of_deg_lt ?_
          have hlt := hred.2.2 hover
          have hle_sum : ∑ i : Fin n, (β i).val ≤ ∑ i : Fin n, (α i).val :=
            Finset.sum_le_sum fun i _ ↦ hβα i
          omega
        · push Not at hover
          -- No coordinate overflowed: `δ i = diff i + γ i`, so `deg δ = deg α` and
          -- `lexIndex δ - lexIndex α = lexIndex γ - lexIndex β < 0`!
          have hδ_val : ∀ i : Fin n, (δ i).val = diff i + (γ i).val := fun i ↦
            redExp_eq_of_lt (hover i)
          have hδ_deg : ∑ i : Fin n, (δ i).val = ∑ i : Fin n, (α i).val := by
            simp_rw [hδ_val]; rw [hdeg_add, hdeg_eq]
            have hle_sum : ∑ i : Fin n, (β i).val ≤ ∑ i : Fin n, (α i).val :=
              Finset.sum_le_sum fun i _ ↦ hβα i
            omega
          have hlex_γβ : lexIndex q γ < lexIndex q β := by
            unfold gradedLexRank at hγlt; rw [hdeg_eq] at hγlt
            dsimp only [q] at hγlt ⊢; omega
          have hlex_δα : lexIndex q δ < lexIndex q α := by
            have h1 : lexIndex q δ + lexIndex q β = lexIndex q α + lexIndex q γ := by
              simp_rw [lexIndex_eq]
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hδ_val i, ← Nat.add_mul, ← Nat.add_mul]
              congr 1
              have : diff i + (β i).val = (α i).val := Nat.sub_add_cancel (hβα i)
              omega
            omega
          unfold gradedLexRank
          rw [hδ_deg]
          dsimp only [q] at hlex_δα ⊢
          omega
    exact (Finset.mem_filter.mp hα).2 hα_in
  -- 4. Compute `finrank` for EVERY `d : ℕ`!
  have hfinrank : ∀ d : ℕ, (Δ.filter fun α ↦ ∑ i : Fin n, (α i).val ≤ d).card =
      Module.finrank F (LinearMap.range (rmRestrictMap F (d := d) S)) := by
    intro d
    let R := (d + 1) * q ^ n
    have hflt_eq : (Δ.filter fun α ↦ ∑ i : Fin n, (α i).val ≤ d) =
        Δ.filter fun α ↦ gradedLexRank α < R := by
      ext α
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ ↦ ?_
      unfold gradedLexRank
      have hα := lexIndex_lt_pow α
      constructor
      · intro hle
        have : (∑ i : Fin n, (α i).val) * q ^ n + q ^ n ≤ (d + 1) * q ^ n := by
          have : ((∑ i : Fin n, (α i).val) + 1) * q ^ n ≤ (d + 1) * q ^ n :=
            Nat.mul_le_mul_right _ (by omega)
          linarith
        omega
      · intro hlt
        by_contra hgt
        have : (d + 1) * q ^ n ≤ (∑ i : Fin n, (α i).val) * q ^ n :=
          Nat.mul_le_mul_right _ (by omega)
        omega
    let Δd := Δ.filter fun α ↦ ∑ i : Fin n, (α i).val ≤ d
    have hspan_eq : Submodule.span F (Set.range (fun α : Δd ↦ monEval S α.1)) =
        LinearMap.range (rmRestrictMap F (d := d) S) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨α, rfl⟩
        have hdeg : ∑ i : Fin n, (α.1 i).val ≤ d := (Finset.mem_filter.mp α.2).2
        refine ⟨⟨fun x ↦ MvPolynomial.eval x (monPoly α.1),
          Cslib.Code.mem_reedMuller.mpr ⟨monPoly α.1, (totalDegree_monPoly_le α.1).trans hdeg,
            rfl⟩⟩,
          funext fun x ↦ eval_monPoly α.1 x.1⟩
      · rintro _ ⟨f, rfl⟩
        obtain ⟨P, hPdeg, hPfun⟩ := Cslib.Code.mem_reedMuller.mp f.2
        have hfeq : rmRestrictMap F S f =
            ∑ m ∈ P.support, P.coeff m • (fun x : S ↦ ∏ i : Fin n, x.1 i ^ m i) := by
          ext x
          change f.1 x.1 = _
          rw [← hPfun]
          dsimp only
          conv_lhs => rw [P.as_sum]
          rw [map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul, MvPolynomial.eval_monomial]
          congr 1
          rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
        rw [hfeq]
        refine Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ ?_
        have hm_deg : ∑ i : Fin n, m i ≤ d := by
          have h1 : m.sum (fun _ e ↦ e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
          rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ rfl)] at h1
          exact h1.trans hPdeg
        have hred := prod_pow_eq_monEval S (fun i ↦ m i)
        set β : Fin n → Fin q := fun i ↦ ⟨redExp q (m i), redExp_lt hq (m i)⟩
        rw [hred.1]
        have hβdeg : ∑ i : Fin n, (β i).val ≤ d := hred.2.1.trans hm_deg
        have hβR : gradedLexRank β < R := by
          unfold gradedLexRank
          have hβ := lexIndex_lt_pow β
          have : (∑ i : Fin n, (β i).val) * q ^ n + q ^ n ≤ (d + 1) * q ^ n := by
            have : ((∑ i : Fin n, (β i).val) + 1) * q ^ n ≤ (d + 1) * q ^ n :=
              Nat.mul_le_mul_right _ (by omega)
            linarith
          omega
        have hin := hspan_prefix R β hβR
        rw [← hflt_eq] at hin
        have hset : ((Δd.image (monEval S)) : Set (S → F)) =
            Set.range (fun α : Δd ↦ monEval S α.1) := by
          ext v
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_range, Subtype.exists,
            exists_prop]
          rfl
        rwa [hset] at hin
    have hli : LinearIndependent F (fun α : Δd ↦ monEval S α.1) :=
      hLI_prefix Δd (Finset.filter_subset _ _)
    rw [← hspan_eq, finrank_span_eq_card hli, Fintype.card_coe]
  -- 5. `Δ.card = S.card` by evaluating `hfinrank` at `d = n * (q - 1)` where `rmRestrictMap` is
  --    surjective (via `span_monEval_eq_top`)!
  have hΔ_card : Δ.card = S.card := by
    let D := n * (q - 1)
    have hAll : (Δ.filter fun α ↦ ∑ i : Fin n, (α i).val ≤ D) = Δ := by
      refine Finset.filter_true_of_mem fun α _ ↦ ?_
      calc ∑ i : Fin n, (α i).val ≤ ∑ _i : Fin n, (q - 1) :=
            Finset.sum_le_sum fun i _ ↦ by have := (α i).2; omega
        _ = n * (q - 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hrange_top : LinearMap.range (rmRestrictMap F (d := D) S) = ⊤ := by
      rw [eq_top_iff, ← span_monEval_eq_top S, Submodule.span_le]
      rintro _ ⟨α, rfl⟩
      have hαdeg : ∑ i : Fin n, (α i).val ≤ D := by
        calc ∑ i : Fin n, (α i).val ≤ ∑ _i : Fin n, (q - 1) :=
              Finset.sum_le_sum fun i _ ↦ by have := (α i).2; omega
          _ = n * (q - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact ⟨⟨fun x ↦ MvPolynomial.eval x (monPoly α),
        Cslib.Code.mem_reedMuller.mpr ⟨monPoly α, (totalDegree_monPoly_le α).trans hαdeg, rfl⟩⟩,
        funext fun x ↦ eval_monPoly α x.1⟩
    have h1 := hfinrank D
    rw [hAll, hrange_top, finrank_top, Module.finrank_pi, Fintype.card_coe] at h1
    exact h1
  exact ⟨Δ, hΔ_down, hΔ_card, hfinrank⟩

/-- **Lemma 6.6** (`golovnevGHNY2024` Corollary 1.4; `main.tex:1483-1488`), general subset form:
For any finite field `F` of size `q`, any `n, d : ℕ`, and any subset `S : Finset (Fin n → F)`, the
dimension of the punctured Reed–Muller code $\mathrm{RM}[n, q, d]|_S$ is at least
$|M_q^n(|S|)_{\le d}|$. -/
theorem puncturedRM_finrank_ge {n d : ℕ} (S : Finset (Fin n → F)) :
    (lexInitialSegmentDeg (Fintype.card F) n S.card d).card ≤
      Module.finrank F (LinearMap.range (rmRestrictMap F (d := d) S)) := by
  obtain ⟨Δ, hΔ_down, hΔ_card, hfin⟩ := exists_downSet_finrank_eq (F := F) S
  rw [← hfin d, ← hΔ_card]
  exact downSet_deg_card_ge_lex (card_field_ge_two F) n Δ hΔ_down d

/-- **Lemma 6.6** (`golovnevGHNY2024` Corollary 1.4; `main.tex:1483-1488`), exact dual-span
formulation matching `main.tex:1485`: the dimension of the subspace of `(RM[n,q,d] → F)` spanned by
the evaluation functionals `{(f(x))_{f ∈ RM[n,q,d]} | x ∈ S}` is at least `|M_q^n(|S|)_{\le d}|`. -/
theorem puncturedRM_evalSpan_finrank_ge {n d : ℕ} (S : Finset (Fin n → F)) :
    (lexInitialSegmentDeg (Fintype.card F) n S.card d).card ≤
      Module.finrank F (Submodule.span F
        ((fun x (f : Cslib.Code.reedMuller F n d) ↦ f.1 x) '' (S : Set (Fin n → F)))) := by
  -- Row rank = column rank: `LinearMap.range (rmRestrictMap F S)` and the span of evaluation
  -- functionals have identical `Module.finrank` (both equal the rank of the evaluation pairing)!
  let evalDual : (S → F) →ₗ[F] (Cslib.Code.reedMuller F n d → F) :=
    { toFun := fun c f ↦ ∑ x : S, c x * f.1 x.1
      map_add' := fun c₁ c₂ ↦ funext fun f ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ funext fun f ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply] }
  have hrange_eq : LinearMap.range evalDual =
      Submodule.span F
        ((fun x (f : Cslib.Code.reedMuller F n d) ↦ f.1 x) '' (S : Set (Fin n → F))) := by
    classical
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      have hsum : evalDual c = ∑ x : S, c x • (fun f : Cslib.Code.reedMuller F n d ↦ f.1 x.1) := by
        ext f; simp [evalDual, Finset.sum_apply]
      rw [hsum]
      exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨x.1, x.2, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨x, hxS, rfl⟩
      refine ⟨fun y : S ↦ if y.1 = x then 1 else 0, funext fun f ↦ ?_⟩
      simp only [evalDual, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single (⟨x, hxS⟩ : S)
        (fun y _ hne ↦ by simp [show y.1 ≠ x from fun h ↦ hne (Subtype.ext h)])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp
  -- `evalDual` is the transpose of `rmRestrictMap` under the standard dot pairing, so
  -- `ker evalDual = {c | ∀ v ∈ range (rmRestrictMap F S), ∑ x, c x * v x = 0}`!
  let dotMap : (S → F) →ₗ[F] Module.Dual F (LinearMap.range (rmRestrictMap F (d := d) S)) :=
    { toFun := fun c ↦
        { toFun := fun v ↦ ∑ x : S, c x * v.1 x
          map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun a v ↦ by simp [mul_left_comm, ← Finset.mul_sum] }
      map_add' := fun c₁ c₂ ↦ by ext v; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by ext v; simp [mul_assoc, ← Finset.mul_sum] }
  have hker_eq : LinearMap.ker evalDual = LinearMap.ker dotMap := by
    ext c
    simp only [LinearMap.mem_ker, evalDual, dotMap, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro hc
      ext ⟨v, f, rfl⟩
      exact congrFun hc f
    · intro hc
      ext f
      exact LinearMap.congr_fun hc ⟨rmRestrictMap F S f, f, rfl⟩
  have hdot_surj : Function.Surjective dotMap := by
    intro φ
    -- Extend `φ : range →ₗ[F] F` to `ψ : (S → F) →ₗ[F] F` using a complement!
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend φ
    classical
    refine ⟨fun x : S ↦ ψ (Pi.single x 1), ?_⟩
    ext v
    have hv_eq : v.1 = ∑ x : S, v.1 x • Pi.single x (1 : F) := by
      ext y; simp [Finset.sum_apply, Pi.single_apply]
    have h1 : φ v = ψ v.1 := by
      have := LinearMap.congr_fun hψ v
      simpa using this.symm
    rw [h1]
    conv_rhs => rw [hv_eq]
    simp only [dotMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul, mul_comm]
  have hfin_eq : Module.finrank F (LinearMap.range evalDual) =
      Module.finrank F (LinearMap.range (rmRestrictMap F (d := d) S)) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker evalDual
    have h2 := LinearMap.finrank_range_add_finrank_ker dotMap
    rw [LinearMap.range_eq_top.mpr hdot_surj, finrank_top, Subspace.dual_finrank_eq,
      ← hker_eq] at h2
    omega
  rw [← hrange_eq, hfin_eq]
  exact puncturedRM_finrank_ge S

/-- Corollary of **Lemma 6.6** (`main.tex:1483-1488`) for `S.card = q ^ r`. -/
theorem puncturedRM_evalSpan_finrank_ge_pow {n d r : ℕ} (S : Finset (Fin n → F))
    (hS : S.card = Fintype.card F ^ r) :
    (lexInitialSegmentDeg (Fintype.card F) n (Fintype.card F ^ r) d).card ≤
      Module.finrank F (Submodule.span F
        ((fun x (f : Cslib.Code.reedMuller F n d) ↦ f.1 x) '' (S : Set (Fin n → F)))) := by
  rw [← hS]
  exact puncturedRM_evalSpan_finrank_ge S

end Lemma66

section ExplicitBounds

private theorem sum_filter_tail_eq {n r : ℕ} (hrn : r ≤ n) (g : Fin n → ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n - r ≤ i.val), g i =
      ∑ j : Fin r, g ⟨n - r + j.val, by omega⟩ := by
  refine Finset.sum_bij
    (fun i hi ↦ ⟨i.val - (n - r), by have := (Finset.mem_filter.mp hi).2; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a ha b hb h ↦ by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega))
    (fun j _ ↦ ⟨⟨n - r + j.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
      Fin.ext (by dsimp only; omega)⟩)
    (fun i hi ↦ by
      have hi' := (Finset.mem_filter.mp hi).2
      congr 1; exact Fin.ext (by dsimp only; omega))

private theorem lexIndex_lt_pow_iff {q n r : ℕ} (hq : 2 ≤ q) (hrn : r ≤ n) (v : Fin n → Fin q) :
    lexIndex q v < q ^ r ↔ ∀ i : Fin n, i.val < n - r → (v i).val = 0 := by
  constructor
  · intro hlt i hi
    by_contra hne
    have h1 : 1 ≤ (v i).val := Nat.pos_of_ne_zero hne
    have hexp : r ≤ n - 1 - i.val := by omega
    have hterm : q ^ r ≤ (v i).val * q ^ (n - 1 - i.val) := by
      calc q ^ r ≤ q ^ (n - 1 - i.val) := Nat.pow_le_pow_right (by omega) hexp
        _ = 1 * q ^ (n - 1 - i.val) := (one_mul _).symm
        _ ≤ (v i).val * q ^ (n - 1 - i.val) := Nat.mul_le_mul_right _ h1
    have hle : (v i).val * q ^ (n - 1 - i.val) ≤ lexIndex q v := by
      rw [lexIndex_eq]
      exact Finset.single_le_sum (f := fun j : Fin n ↦ (v j).val * q ^ (n - 1 - j.val))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  · intro hzero
    let w : Fin r → Fin q := fun j ↦ v ⟨n - r + j.val, by omega⟩
    have hsum : lexIndex q v = lexIndex q w := by
      rw [lexIndex_eq, lexIndex_eq]
      have hsplit : ∑ i : Fin n, (v i).val * q ^ (n - 1 - i.val) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n - r ≤ i.val),
            (v i).val * q ^ (n - 1 - i.val) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
        have hilt : i.val < n - r := by
          by_contra hge; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩)
        rw [hzero i hilt, zero_mul]
      rw [hsplit, sum_filter_tail_eq hrn (fun i : Fin n ↦ (v i).val * q ^ (n - 1 - i.val))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp : n - 1 - (n - r + j.val) = r - 1 - j.val := by omega
      simp only [w, hexp]
    rw [hsum]
    exact lexIndex_lt_pow w

/-- Exact binomial formula (`main.tex:1489`, sharp boundary `d ≤ q - 1`):
when `d ≤ q - 1` and `r ≤ n`, `|M_q^n(q^r)_{\le d}| = Nat.choose (r + d) d`. -/
theorem card_lexInitialSegmentDeg_pow_of_le {q n r d : ℕ} (hq : 2 ≤ q) (hrn : r ≤ n)
    (hdq : d ≤ q - 1) :
    (lexInitialSegmentDeg q n (q ^ r) d).card = Nat.choose (r + d) d := by
  have hmem_iff := lexIndex_lt_pow_iff hq hrn
  -- Biject `lexInitialSegmentDeg q n (q ^ r) d` with `Sym (Fin (r + 1)) d` (stars-and-bars)!
  have hbij : (lexInitialSegmentDeg q n (q ^ r) d).card = Fintype.card (Sym (Fin (r + 1)) d) := by
    let toSym (v : Fin n → Fin q) (hv : ∑ i : Fin n, (v i).val ≤ d) : Sym (Fin (r + 1)) d :=
      let s0 : Finset (Fin r) := Finset.univ
      let m : Multiset (Fin (r + 1)) :=
        (∑ j : Fin r, Multiset.replicate (v ⟨n - r + j.val, by omega⟩).val j.castSucc) +
          Multiset.replicate (d - ∑ j : Fin r, (v ⟨n - r + j.val, by omega⟩).val) (Fin.last r)
      ⟨m, by
        have hsum_le : ∑ j : Fin r, (v ⟨n - r + j.val, by omega⟩).val ≤ d := by
          refine le_trans ?_ hv
          calc ∑ j : Fin r, (v ⟨n - r + j.val, by omega⟩).val
              = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n - r ≤ i.val), (v i).val :=
                (sum_filter_tail_eq hrn (fun i : Fin n ↦ (v i).val)).symm
            _ ≤ ∑ i : Fin n, (v i).val :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
                  Nat.zero_le _
        simp only [m, Multiset.card_add, Multiset.card_sum, Multiset.card_replicate]
        omega⟩
    have hcount_cast : ∀ (v : Fin n → Fin q) (hv : ∑ i : Fin n, (v i).val ≤ d) (j : Fin r),
        Multiset.count j.castSucc (toSym v hv).1 = (v ⟨n - r + j.val, by omega⟩).val := by
      intro v hv j
      simp only [toSym, Multiset.count_add, Multiset.count_sum', Multiset.count_replicate]
      have hlast_ne : Fin.last r ≠ j.castSucc := Fin.ne_of_gt j.castSucc_lt_last
      simp only [hlast_ne, ↓reduceIte, add_zero]
      rw [Finset.sum_eq_single j (fun k _ hne ↦ by
        simp [show k.castSucc ≠ j.castSucc from fun h ↦ hne (Fin.castSucc_inj.mp h)])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun v hv ↦ toSym v (Finset.mem_filter.mp hv).2)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ ?_)
      (fun s _ ↦ ?_)
    · have ha0 := (hmem_iff a).mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      have hb0 := (hmem_iff b).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
      ext i
      by_cases hi : i.val < n - r
      · exact (ha0 i hi).trans (hb0 i hi).symm
      · let j : Fin r := ⟨i.val - (n - r), by omega⟩
        have hij : (⟨n - r + j.val, by omega⟩ : Fin n) = i := Fin.ext (by simp [j]; omega)
        have hc := congrArg (fun t : Sym (Fin (r + 1)) d ↦ Multiset.count j.castSucc t.1) h
        rw [hcount_cast a (Finset.mem_filter.mp ha).2,
          hcount_cast b (Finset.mem_filter.mp hb).2, hij] at hc
        exact hc
    · -- Inverse: given `s : Sym (Fin (r + 1)) d`, build `v : Fin n → Fin q`!
      let v : Fin n → Fin q := fun i ↦
        if hi : n - r ≤ i.val then
          ⟨Multiset.count (⟨i.val - (n - r), by omega⟩ : Fin r).castSucc s.1, by
            have hle : Multiset.count (⟨i.val - (n - r), by omega⟩ : Fin r).castSucc s.1 ≤ d :=
              (Multiset.count_le_card _ _).trans (le_of_eq s.2)
            omega⟩
        else ⟨0, by omega⟩
      have hv_zero : ∀ i : Fin n, i.val < n - r → (v i).val = 0 := fun i hi ↦ by
        simp only [v, show ¬ n - r ≤ i.val by omega, ↓reduceDIte]
      have htot : ∑ x : Fin (r + 1), Multiset.count x s.1 = d := by
        calc ∑ x : Fin (r + 1), Multiset.count x s.1
            = ∑ x ∈ s.1.toFinset, Multiset.count x s.1 := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
              exact Multiset.count_eq_zero.mpr (by simpa using hx)
          _ = Multiset.card s.1 := Multiset.toFinset_sum_count_eq s.1
          _ = d := s.2
      rw [Fin.sum_univ_castSucc] at htot
      have hv_sum : ∑ i : Fin n, (v i).val ≤ d := by
        have h1 : ∑ i : Fin n, (v i).val =
            ∑ j : Fin r, Multiset.count j.castSucc s.1 := by
          have hsub : ∑ i : Fin n, (v i).val =
              ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n - r ≤ i.val), (v i).val := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
            have hlt : i.val < n - r := by
              by_contra hge; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩)
            exact hv_zero i hlt
          rw [hsub, sum_filter_tail_eq hrn (fun i : Fin n ↦ (v i).val)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hge : n - r ≤ n - r + j.val := by omega
          have hsubj : (⟨n - r + j.val - (n - r), by omega⟩ : Fin r) = j :=
            Fin.ext (by dsimp only; omega)
          simp only [v, hge, ↓reduceDIte, hsubj]
        rw [h1]
        omega
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hmem_iff v).mpr hv_zero⟩, hv_sum⟩, ?_⟩
      apply Subtype.ext
      refine Multiset.ext.mpr fun x ↦ ?_
      refine Fin.lastCases ?_ (fun j ↦ ?_) x
      · -- `x = Fin.last r`
        simp only [toSym, Multiset.count_add, Multiset.count_sum', Multiset.count_replicate]
        have hzero_sum : ∑ j : Fin r, (if j.castSucc = Fin.last r then
            (v ⟨n - r + j.val, by omega⟩).val else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            simp [Fin.ne_of_lt j.castSucc_lt_last]
        rw [hzero_sum, zero_add]
        simp only [↓reduceIte]
        have hsum_v : ∑ j : Fin r, (v ⟨n - r + j.val, by omega⟩).val =
            ∑ j : Fin r, Multiset.count j.castSucc s.1 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hge : n - r ≤ n - r + j.val := by omega
          have hsub : n - r + j.val - (n - r) = j.val := by omega
          simp only [v, hge, ↓reduceDIte]
          congr 2; exact Fin.ext hsub
        rw [hsum_v]
        omega
      · -- `x = j.castSucc`
        rw [hcount_cast v hv_sum j]
        have hge : n - r ≤ n - r + j.val := by omega
        have hsub : n - r + j.val - (n - r) = j.val := by omega
        simp only [v, hge, ↓reduceDIte]
        congr 2; exact Fin.ext hsub
  rw [hbij, Sym.card_sym_eq_choose, Fintype.card_fin]
  congr 1
  omega

/-- Compiling witness showing that the exact binomial equality
$|M_q^n(q^r)_{\le d}| = \binom{r + d}{d}$ (`main.tex:1489`) fails at the boundary $d = q$
($q = d = r = 2$ gives $4 \ne 6$), confirming that the sharp hypothesis is $d \le q - 1$. -/
theorem counterexample_lexInitialSegmentDeg_eq_choose :
    (lexInitialSegmentDeg 2 2 (2 ^ 2) 2).card = 4 ∧ Nat.choose (2 + 2) 2 = 6 := by
  decide

private theorem prod_range_sub_eq_factorial (d : ℕ) :
    ∏ j ∈ Finset.range d, (d - j) = d.factorial := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ, mul_comm, ← ih]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ by omega

private theorem prod_range_sub_eq_descFactorial (r d : ℕ) :
    ∏ j ∈ Finset.range d, (r - j) = r.descFactorial d := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Nat.descFactorial_succ, mul_comm, ih]

private theorem pow_le_pow_mul_choose {r d : ℕ} (hdr : d ≤ r) :
    r ^ d ≤ d ^ d * Nat.choose r d := by
  have hprod_le : ∏ j ∈ Finset.range d, (r * (d - j)) ≤
      ∏ j ∈ Finset.range d, ((r - j) * d) := by
    refine Finset.prod_le_prod fun j hj ↦ ?_
    have hjd : j < d := Finset.mem_range.mp hj
    have h1 : r * d = r * (d - j) + r * j := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have h2 : r * d = (r - j) * d + j * d := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h3 : j * d ≤ r * j := by
      rw [mul_comm j d]
      exact Nat.mul_le_mul_right j hdr
    omega
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_range, prod_range_sub_eq_factorial, prod_range_sub_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose] at hprod_le
  have hmul : d.factorial * r ^ d ≤ d.factorial * (d ^ d * Nat.choose r d) := by
    calc d.factorial * r ^ d = r ^ d * d.factorial := mul_comm _ _
      _ ≤ d.factorial * Nat.choose r d * d ^ d := hprod_le
      _ = d.factorial * (d ^ d * Nat.choose r d) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.factorial_pos d)

/-- Universal explicit lower bound (`main.tex:1495`): for all `q ≥ 2`, `d ≥ 1`, and `1 ≤ t ≤ q^n`,
`((Nat.log q t : ℝ) / d) ^ d ≤ |M_q^n(t)_{\le d}|`. -/
theorem pow_div_le_card_lexInitialSegmentDeg {q n t d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d)
    (ht1 : 1 ≤ t) (htn : t ≤ q ^ n) :
    ((Nat.log q t : ℝ) / (d : ℝ)) ^ d ≤ ((lexInitialSegmentDeg q n t d).card : ℝ) := by
  set r := Nat.log q t
  have hr_pow : q ^ r ≤ t := Nat.pow_log_le_self q (by omega)
  have hrn : r ≤ n :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < q)).mp (hr_pow.trans htn)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hdr : d ≤ r
  · -- Embed `{0, 1}`-vectors of weight `d` in the last `r` coordinates into `M_q^n(q^r)_{\le d}`!
    have hchoose_le : Nat.choose r d ≤ (lexInitialSegmentDeg q n t d).card := by
      refine le_trans ?_ (lexInitialSegmentDeg_mono hr_pow)
      have hcard_p : (Finset.powersetCard d (Finset.univ : Finset (Fin r))).card =
          Nat.choose r d := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [← hcard_p]
      let f : Finset (Fin r) → (Fin n → Fin q) := fun S i ↦
        if hi : n - r ≤ i.val then
          if (⟨i.val - (n - r), by omega⟩ : Fin r) ∈ S then ⟨1, by omega⟩ else ⟨0, by omega⟩
        else ⟨0, by omega⟩
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro S hS
        have hScard : S.card = d := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS)).2
        rw [Finset.mem_coe, mem_lexInitialSegmentDeg_iff]
        refine ⟨(lexIndex_lt_pow_iff hq hrn (f S)).mpr fun i hi ↦ ?_, ?_⟩
        · simp only [f, show ¬ n - r ≤ i.val by omega, ↓reduceDIte]
        · have hsum : ∑ i : Fin n, (f S i).val = S.card := by
            have hsub : ∑ i : Fin n, (f S i).val =
                ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n - r ≤ i.val), (f S i).val := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
              have hlt : i.val < n - r := by
                by_contra hge
                exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩)
              simp only [f, show ¬ n - r ≤ i.val by omega, ↓reduceDIte]
            rw [hsub]
            have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n - r ≤ i.val), (f S i).val =
                ∑ j : Fin r, (if j ∈ S then 1 else 0) := by
              rw [sum_filter_tail_eq hrn (fun i : Fin n ↦ (f S i).val)]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hge : n - r ≤ n - r + j.val := by omega
              have hsubj : (⟨n - r + j.val - (n - r), by omega⟩ : Fin r) = j :=
                Fin.ext (by dsimp only; omega)
              simp only [f, hge, ↓reduceDIte, hsubj]
              split_ifs <;> rfl
            rw [hbij, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext j; simp
          omega
      · intro S₁ _ S₂ _ hEq
        ext j
        have hcoord := congrArg (fun v : Fin n → Fin q ↦ (v ⟨n - r + j.val, by omega⟩).val) hEq
        have hge : n - r ≤ n - r + j.val := by omega
        have hsub : (⟨n - r + j.val - (n - r), by omega⟩ : Fin r) = j :=
          Fin.ext (by dsimp only; omega)
        simp only [f, hge, ↓reduceDIte, hsub] at hcoord
        constructor <;> intro hj
        · by_contra hj2
          simp [hj, hj2] at hcoord
        · by_contra hj1
          simp [hj, hj1] at hcoord
    have hnat : r ^ d ≤ d ^ d * Nat.choose r d := pow_le_pow_mul_choose hdr
    have hreal : (r : ℝ) ^ d ≤ (d : ℝ) ^ d * (Nat.choose r d : ℝ) := by exact_mod_cast hnat
    have hdiv : ((r : ℝ) / (d : ℝ)) ^ d ≤ (Nat.choose r d : ℝ) := by
      rw [div_pow, div_le_iff₀ (pow_pos hd_pos d)]
      linarith
    exact hdiv.trans (Nat.cast_le.mpr hchoose_le)
  · -- `r < d`: LHS `≤ 1`, while `0 ∈ lexInitialSegmentDeg q n t d` gives RHS `≥ 1`!
    have hle1 : (r : ℝ) / (d : ℝ) ≤ 1 := by
      rw [div_le_one hd_pos]
      exact Nat.cast_le.mpr (by omega)
    have hpow_le : ((r : ℝ) / (d : ℝ)) ^ d ≤ 1 :=
      pow_le_one₀ (div_nonneg (Nat.cast_nonneg r) hd_pos.le) hle1
    have h0_mem : (fun _ : Fin n ↦ (⟨0, by omega⟩ : Fin q)) ∈ lexInitialSegmentDeg q n t d := by
      rw [mem_lexInitialSegmentDeg_iff]
      refine ⟨?_, ?_⟩
      · rw [lexIndex_eq]; simp; omega
      · simp
    have hcard_ge : 1 ≤ (lexInitialSegmentDeg q n t d).card :=
      Finset.card_pos.mpr ⟨_, h0_mem⟩
    exact hpow_le.trans (by exact_mod_cast hcard_ge)

end ExplicitBounds

end Papers.arxiv_2605_22813
