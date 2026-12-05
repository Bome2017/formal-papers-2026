module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangxu Yang, Jiapeng Zhang, "Exponential
   Separation of Quantum and Classical One-Way Numbers-on-Forehead Communication",
   arXiv:2603.22795, https://arxiv.org/abs/2603.22795. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Communication.NOF.Discrepancy
public import CslibFrontier.Probability.Entropy
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2603_22795.Preliminaries
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.Foundations.Data.Finset.ExpectResample
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Finset.Piecewise
import Mathlib.NumberTheory.AddCharacter.Trace
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Field Generalized Inner Product Disperser and Cylinder-Intersection Extractor

This module formalizes Section 3.1 (`QCCvsRCC.tex:9-45`, arXiv:2603.22795):

- `gipField`: the `k`-party generalized inner product `GIP_{q,r}^k : (F^r)^k → F` over a finite
  field `F` (`QCCvsRCC.tex:10-16`).
- `pow_norm_expect_mul_prod_le`: the `(k - 1)`-step complex BNS–Chung cube bound (exponent
  `2 ^ (k - 1)` rather than `2 ^ k`), yielding the tight Lindsey-type exponent `r / 2 ^ (k - 1)`.
- `gipField_disperser`: Lemma `disperser` (`QCCvsRCC.tex:19-24`), proved unconditionally from
  finite-field additive character orthogonality and the `(k - 1)`-step complex cube bound:
  for `r ≥ 2 ^ (k + 1)` and any cylinder intersection `S` of size `|S| ≥ q ^ (r * k - 1)`,
  `Pr_{x ∈ S}[GIP(x) = v] ≤ 1 / q + q * (k / q) ^ 4`.
- `gadget` and `gadget_extractor`: the explicit prefix-truncated finite-field GIP gadget and
  Lemma `extractor` (`QCCvsRCC.tex:26-45`), together with the unconditional entropy lower bound
  `entropy_gadget_ge` and formalization-note witnesses for `r = 2^k` vs `r = 2^{k+1}` and
  non-uniformity of `GIP` for `k ≥ 3`.
-/

public section

namespace Papers.arxiv_2603_22795

open Cslib Cslib.Communication Cslib.Probability Finset Function
open scoped BigOperators ENNReal

/-! ### Complex `(k - 1)`-step BNS–Chung cube lemma -/

section ComplexCube

/-- Conjugation parity operator: identity on even counts and complex conjugation on odd counts. -/
def conjIfOdd (n : ℕ) (z : ℂ) : ℂ :=
  if Even n then z else star z

private theorem conjIfOdd_zero (z : ℂ) : conjIfOdd 0 z = z := by
  simp [conjIfOdd]

private theorem conjIfOdd_mul (n : ℕ) (u v : ℂ) :
    conjIfOdd n (u * v) = conjIfOdd n u * conjIfOdd n v := by
  unfold conjIfOdd
  split_ifs <;> simp

private theorem conjIfOdd_star (n : ℕ) (z : ℂ) :
    conjIfOdd n (star z) = conjIfOdd (n + 1) z := by
  unfold conjIfOdd
  by_cases hn : Even n
  · have hodd : ¬ Even (n + 1) := by
      rw [Nat.even_add_one]
      exact not_not.mpr hn
    simp [hn, hodd]
  · have heven : Even (n + 1) := by
      rw [Nat.even_add_one]
      exact hn
    simp [hn, heven]

private theorem piecewise_update_update {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    {S : Finset ι} {j : ι} (hj : j ∉ S) (a b : ∀ i, X i) (c d : X j) :
    S.piecewise (update b j d) (update a j c) = update (S.piecewise b a) j c := by
  funext i
  by_cases hij : i = j
  · subst hij; simp [hj]
  · by_cases hi : i ∈ S <;> simp [hi, hij]

private theorem piecewise_insert_update_update {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    {S : Finset ι} {j : ι} (hj : j ∉ S) (a b : ∀ i, X i) (c d : X j) :
    (insert j S).piecewise (update b j d) (update a j c) = update (S.piecewise b a) j d := by
  rw [piecewise_insert, piecewise_update_update hj, update_idem, update_self]

/-- Triangle inequality for the uniform average of a complex-valued function over a finset. -/
private theorem norm_expect_le {α : Type*} (s : Finset α) (f : α → ℂ) :
    ‖𝔼 x ∈ s, f x‖ ≤ 𝔼 x ∈ s, ‖f x‖ := by
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, norm_div,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le s f) (Nat.cast_nonneg _)

/-- Complex Cauchy–Schwarz inequality for `Finset.expect`. -/
private theorem norm_expect_mul_sq_le {α : Type*} (s : Finset α) (u v : α → ℂ) :
    ‖𝔼 x ∈ s, u x * v x‖ ^ 2 ≤ (𝔼 x ∈ s, ‖u x‖ ^ 2) * (𝔼 x ∈ s, ‖v x‖ ^ 2) := by
  have h1 : ‖𝔼 x ∈ s, u x * v x‖ ≤ 𝔼 x ∈ s, ‖u x‖ * ‖v x‖ := by
    refine (norm_expect_le s (fun x => u x * v x)).trans_eq ?_
    exact Finset.expect_congr rfl fun x _ => norm_mul _ _
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (expect_mul_sq_le_sq_mul_sq s _ _)

/-- Squared norm of a complex average expanded as a double expectation. -/
private theorem norm_expect_sq_eq_complex {α : Type*} (s : Finset α) (f : α → ℂ) :
    ((‖𝔼 x ∈ s, f x‖ ^ 2 : ℝ) : ℂ) = 𝔼 x ∈ s, 𝔼 y ∈ s, f x * star (f y) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm,
    starRingEnd_apply]
  have hstar : star (𝔼 x ∈ s, f x) = 𝔼 y ∈ s, star (f y) := by
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, ← starRingEnd_apply,
      map_div₀, map_sum, map_natCast]
    rfl
  rw [hstar, Finset.expect_mul_expect]

/-- **The `(k - 1)`-step complex BNS–Chung cube lemma**: for `T` a set of players not containing
`i₀`, `k - 1 = #T` applications of Cauchy–Schwarz followed by a final triangle inequality on
player `i₀` yield exponent `2 ^ #T` (saving a factor of `2` over the `k`-step cube lemma). -/
theorem pow_norm_expect_mul_prod_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (i₀ : ι) (T : Finset ι) (hi₀ : i₀ ∉ T)
    (F : (∀ i, X i) → ℂ) (g : ι → (∀ i, X i) → ℂ)
    (hg : ∀ i ∈ insert i₀ T, ∀ x (e : X i), g i (update x i e) = g i x)
    (hg1 : ∀ i ∈ insert i₀ T, ∀ x, ‖g i x‖ ≤ 1) :
    ‖𝔼 x, F x * g i₀ x * ∏ i ∈ T, g i x‖ ^ (2 ^ T.card) ≤
      𝔼 a, 𝔼 b, ‖𝔼 e : X i₀,
        ∏ S ∈ T.powerset, conjIfOdd S.card (F (update (S.piecewise b a) i₀ e))‖ := by
  induction T using Finset.induction_on generalizing F g with
  | empty =>
      simp only [card_empty, pow_zero, pow_one, prod_empty, mul_one, powerset_empty,
        prod_singleton, conjIfOdd_zero, piecewise_empty, Fintype.expect_const]
      have hres : 𝔼 x, F x * g i₀ x = 𝔼 x, g i₀ x * 𝔼 e : X i₀, F (update x i₀ e) := by
        rw [← Fintype.expect_expect_update_pi _ i₀]
        refine Finset.expect_congr rfl fun x _ => ?_
        rw [Finset.mul_expect]
        refine Finset.expect_congr rfl fun e _ => ?_
        rw [hg i₀ (mem_insert_self _ _) x e, mul_comm]
      rw [hres]
      refine (norm_expect_le Finset.univ _).trans (Finset.expect_le_expect fun x _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hg1 i₀ (mem_insert_self _ _) x)
  | @insert j T hj ih =>
      have hjne : j ≠ i₀ := fun h => hi₀ (h ▸ mem_insert_self j T)
      have hi₀T : i₀ ∉ T := fun h => hi₀ (mem_insert_of_mem h)
      rw [card_insert_of_notMem hj, pow_succ', pow_mul]
      let H (x : ∀ i, X i) (c : X j) : ℂ :=
        F (update x j c) * g i₀ (update x j c) * ∏ i ∈ T, g i (update x j c)
      -- Resample player `j`'s coordinate, pulling `g j x` outside.
      have hres : 𝔼 x, F x * g i₀ x * ∏ i ∈ insert j T, g i x =
          𝔼 x, g j x * 𝔼 c : X j, H x c := by
        rw [← Fintype.expect_expect_update_pi _ j]
        refine Finset.expect_congr rfl fun x _ => ?_
        rw [Finset.mul_expect]
        refine Finset.expect_congr rfl fun c _ => ?_
        rw [prod_insert hj, hg j (mem_insert_of_mem (mem_insert_self j T)) x c]
        dsimp only [H]
        ring
      -- Cauchy–Schwarz on `x`, using `‖g j x‖ ≤ 1`.
      have hcs : ‖𝔼 x, F x * g i₀ x * ∏ i ∈ insert j T, g i x‖ ^ 2 ≤
          𝔼 x, ‖𝔼 c : X j, H x c‖ ^ 2 := by
        rw [hres]
        refine (norm_expect_mul_sq_le Finset.univ (fun x => g j x)
          (fun x => 𝔼 c : X j, H x c)).trans ?_
        refine mul_le_of_le_one_left (Finset.expect_nonneg fun _ _ => sq_nonneg _) ?_
        refine Finset.expect_le Finset.univ_nonempty fun x _ => ?_
        exact pow_le_one₀ (norm_nonneg _)
          (hg1 j (mem_insert_of_mem (mem_insert_self j T)) x)
      -- Expand squared norm over two copies `c, d : X j` and apply triangle inequality.
      have hexp : 𝔼 x, ‖𝔼 c : X j, H x c‖ ^ 2 ≤
          𝔼 c : X j, 𝔼 d : X j, ‖𝔼 x, (F (update x j c) * star (F (update x j d))) *
            (g i₀ (update x j c) * star (g i₀ (update x j d))) *
            ∏ i ∈ T, (g i (update x j c) * star (g i (update x j d)))‖ := by
        have hcast : ((𝔼 x, ‖𝔼 c : X j, H x c‖ ^ 2 : ℝ) : ℂ) =
            𝔼 c : X j, 𝔼 d : X j, 𝔼 x, (F (update x j c) * star (F (update x j d))) *
              (g i₀ (update x j c) * star (g i₀ (update x j d))) *
              ∏ i ∈ T, (g i (update x j c) * star (g i (update x j d))) := by
          have h1 : ((𝔼 x, ‖𝔼 c : X j, H x c‖ ^ 2 : ℝ) : ℂ) =
              𝔼 x, ((‖𝔼 c : X j, H x c‖ ^ 2 : ℝ) : ℂ) := by
            simp only [Finset.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
              Complex.ofReal_natCast]
          rw [h1]
          calc 𝔼 x, ((‖𝔼 c : X j, H x c‖ ^ 2 : ℝ) : ℂ)
              = 𝔼 x, 𝔼 c : X j, 𝔼 d : X j, H x c * star (H x d) :=
                Finset.expect_congr rfl fun x _ => norm_expect_sq_eq_complex Finset.univ (H x)
            _ = 𝔼 c : X j, 𝔼 x, 𝔼 d : X j, H x c * star (H x d) := Finset.expect_comm _ _ _
            _ = 𝔼 c : X j, 𝔼 d : X j, 𝔼 x, H x c * star (H x d) :=
                Finset.expect_congr rfl fun c _ => Finset.expect_comm _ _ _
            _ = _ := by
                refine Finset.expect_congr rfl fun c _ => Finset.expect_congr rfl fun d _ => ?_
                refine Finset.expect_congr rfl fun x _ => ?_
                dsimp only [H]
                rw [star_mul, star_mul, star_prod, prod_mul_distrib]
                ring
        have hnonneg : 0 ≤ 𝔼 x, ‖𝔼 c : X j, H x c‖ ^ 2 :=
          Finset.expect_nonneg fun _ _ => sq_nonneg _
        calc 𝔼 x, ‖𝔼 c : X j, H x c‖ ^ 2
            = ‖((𝔼 x, ‖𝔼 c : X j, H x c‖ ^ 2 : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
          _ = ‖𝔼 c : X j, 𝔼 d : X j, 𝔼 x, (F (update x j c) * star (F (update x j d))) *
                (g i₀ (update x j c) * star (g i₀ (update x j d))) *
                ∏ i ∈ T, (g i (update x j c) * star (g i (update x j d)))‖ := by
              rw [hcast]
          _ ≤ 𝔼 c : X j, ‖𝔼 d : X j, 𝔼 x, (F (update x j c) * star (F (update x j d))) *
                (g i₀ (update x j c) * star (g i₀ (update x j d))) *
                ∏ i ∈ T, (g i (update x j c) * star (g i (update x j d)))‖ :=
              norm_expect_le Finset.univ _
          _ ≤ _ := Finset.expect_le_expect fun c _ => norm_expect_le Finset.univ _
      -- Induction hypothesis for fixed `(c, d)`.
      have hih (c d : X j) :
          ‖𝔼 x, (F (update x j c) * star (F (update x j d))) *
            (g i₀ (update x j c) * star (g i₀ (update x j d))) *
            ∏ i ∈ T, (g i (update x j c) * star (g i (update x j d)))‖ ^ (2 ^ T.card) ≤
          𝔼 a, 𝔼 b, ‖𝔼 e : X i₀, ∏ S ∈ T.powerset,
            conjIfOdd S.card (F (update (update (S.piecewise b a) i₀ e) j c) *
              star (F (update (update (S.piecewise b a) i₀ e) j d)))‖ := by
        refine ih hi₀T (fun x => F (update x j c) * star (F (update x j d)))
          (fun i x => g i (update x j c) * star (g i (update x j d))) ?_ ?_
        · intro i hi x e
          have hi' : i ∈ insert i₀ (insert j T) := by
            rcases mem_insert.mp hi with rfl | hT
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_insert_of_mem hT)
          by_cases hij : i = j
          · subst hij; simp only [update_idem]
          · rw [update_comm hij e c x, update_comm hij e d x, hg i hi', hg i hi']
        · intro i hi x
          have hi' : i ∈ insert i₀ (insert j T) := by
            rcases mem_insert.mp hi with rfl | hT
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_insert_of_mem hT)
          rw [norm_mul, norm_star]
          exact (mul_le_mul (hg1 i hi' _) (hg1 i hi' _) (norm_nonneg _) zero_le_one).trans_eq
            (one_mul 1)
      -- Resample player `j`'s coordinate of `a` and `b`.
      have hcube :
          𝔼 c : X j, 𝔼 d : X j, 𝔼 a, 𝔼 b, ‖𝔼 e : X i₀, ∏ S ∈ T.powerset,
            conjIfOdd S.card (F (update (update (S.piecewise b a) i₀ e) j c) *
              star (F (update (update (S.piecewise b a) i₀ e) j d)))‖ =
          𝔼 a, 𝔼 b, ‖𝔼 e : X i₀, ∏ S ∈ (insert j T).powerset,
            conjIfOdd S.card (F (update (S.piecewise b a) i₀ e))‖ := by
        symm
        calc 𝔼 a, 𝔼 b, ‖𝔼 e : X i₀, ∏ S ∈ (insert j T).powerset,
                conjIfOdd S.card (F (update (S.piecewise b a) i₀ e))‖
            = 𝔼 a, 𝔼 c : X j, 𝔼 b, 𝔼 d : X j, ‖𝔼 e : X i₀, ∏ S ∈ (insert j T).powerset,
                conjIfOdd S.card
                  (F (update (S.piecewise (update b j d) (update a j c)) i₀ e))‖ := by
              rw [← Fintype.expect_expect_update_pi _ j]
              refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun c _ => ?_
              exact (Fintype.expect_expect_update_pi _ j).symm
          _ = 𝔼 c : X j, 𝔼 d : X j, 𝔼 a, 𝔼 b, ‖𝔼 e : X i₀, ∏ S ∈ (insert j T).powerset,
                conjIfOdd S.card
                  (F (update (S.piecewise (update b j d) (update a j c)) i₀ e))‖ := by
              rw [Finset.expect_comm]
              refine Finset.expect_congr rfl fun c _ => ?_
              rw [Finset.expect_congr rfl fun a _ => Finset.expect_comm _ _ _,
                Finset.expect_comm]
          _ = _ := by
              refine Finset.expect_congr rfl fun c _ => Finset.expect_congr rfl fun d _ => ?_
              refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun b _ => ?_
              congr 1
              refine Finset.expect_congr rfl fun e _ => ?_
              rw [prod_powerset_insert hj, ← prod_mul_distrib]
              refine prod_congr rfl fun S hS => ?_
              have hjS : j ∉ S := fun h => hj (mem_powerset.mp hS h)
              rw [piecewise_update_update hjS, piecewise_insert_update_update hjS,
                card_insert_of_notMem hjS, conjIfOdd_mul, conjIfOdd_star,
                update_comm hjne c e, update_comm hjne d e]
      calc (‖𝔼 x, F x * g i₀ x * ∏ i ∈ insert j T, g i x‖ ^ 2) ^ (2 ^ T.card)
          ≤ (𝔼 c : X j, 𝔼 d : X j, ‖𝔼 x, (F (update x j c) * star (F (update x j d))) *
              (g i₀ (update x j c) * star (g i₀ (update x j d))) *
              ∏ i ∈ T, (g i (update x j c) * star (g i (update x j d)))‖) ^ (2 ^ T.card) :=
            pow_le_pow_left₀ (sq_nonneg _) (hcs.trans hexp) _
        _ ≤ 𝔼 c : X j, 𝔼 d : X j, ‖𝔼 x, (F (update x j c) * star (F (update x j d))) *
              (g i₀ (update x j c) * star (g i₀ (update x j d))) *
              ∏ i ∈ T, (g i (update x j c) * star (g i (update x j d)))‖ ^ (2 ^ T.card) := by
            refine (pow_two_pow_expect_le_expect_pow_two_pow _ _ _).trans ?_
            exact Finset.expect_le_expect fun c _ =>
              pow_two_pow_expect_le_expect_pow_two_pow _ _ _
        _ ≤ 𝔼 c : X j, 𝔼 d : X j, 𝔼 a, 𝔼 b, ‖𝔼 e : X i₀, ∏ S ∈ T.powerset,
              conjIfOdd S.card (F (update (update (S.piecewise b a) i₀ e) j c) *
                star (F (update (update (S.piecewise b a) i₀ e) j d)))‖ :=
            Finset.expect_le_expect fun c _ => Finset.expect_le_expect fun d _ => hih c d
        _ = _ := hcube

end ComplexCube

/-! ### Finite-field Generalized Inner Product and Lemma `disperser` (`QCCvsRCC.tex:10-24`) -/

/-- The `k`-party finite-field Generalized Inner Product `GIP_{q, r}^k : (F^r)^k → F`
(`QCCvsRCC.tex:10-16`):
`gipField x = ∑ j : Fin r, ∏ i : Fin k, x i j`. -/
def gipField {F : Type*} [CommRing F] {k r : ℕ} (x : Fin k → Fin r → F) : F :=
  ∑ j : Fin r, ∏ i : Fin k, x i j

section Disperser

private theorem ringChar_pos_of_finite_field (F : Type*) [Field F] [Finite F] :
    0 < ringChar F := by
  by_contra h0
  have hzero : ringChar F = 0 := by omega
  let : CharP F 0 := hzero ▸ ringChar.charP F
  let : CharZero F := CharP.charP_to_charZero F
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  exact not_finite F

/-- Every finite field admits a primitive complex additive character via `AddChar.traceChar`. -/
private theorem exists_primitive_addChar (F : Type*) [Field F] [Finite F] :
    ∃ ψ : AddChar F ℂ, ψ.IsPrimitive := by
  let p := ringChar F
  have hp_pos : 0 < p := ringChar_pos_of_finite_field F
  let : NeZero p := ⟨hp_pos.ne'⟩
  let : CharP F p := ringChar.charP F
  let hp_fact : Fact p.Prime := CharP.char_is_prime_of_pos F p
  let : Algebra (ZMod p) F := ZMod.algebra F p
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / p)) p :=
    Complex.isPrimitiveRoot_exp p hp_pos.ne'
  exact ⟨AddChar.traceChar F hζ, AddChar.isPrimitive_traceChar hζ⟩

/-- Alternating sum over a cube of `gipField` factors coordinatewise into products of
differences. -/
private theorem gipField_cube_alternating_sum {F : Type*} [Field F] {k r : ℕ} (i₀ : Fin k)
    (a b : Fin k → Fin r → F) (e : Fin r → F) :
    ∑ S ∈ (Finset.univ.erase i₀).powerset,
      (-1 : F) ^ S.card * gipField (update (S.piecewise b a) i₀ e) =
    ∑ j : Fin r, (∏ i ∈ Finset.univ.erase i₀, (a i j - b i j)) * e j := by
  set T := Finset.univ.erase i₀
  have hterm (S : Finset (Fin k)) (_ : S ∈ T.powerset) :
      (-1 : F) ^ S.card * gipField (update (S.piecewise b a) i₀ e) =
      ∑ j : Fin r, ((-1 : F) ^ S.card * ∏ i ∈ T, (S.piecewise b a) i j) * e j := by
    rw [gipField, Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hprod : ∏ i : Fin k, update (S.piecewise b a) i₀ e i j =
        (∏ i ∈ T, (S.piecewise b a) i j) * e j := by
      rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ i₀), update_self, mul_comm]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      rw [update_of_ne (mem_erase.mp hi).1]
    rw [hprod, mul_assoc]
  rw [sum_congr rfl hterm, Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  have hsub : ∏ i ∈ T, (a i j - b i j) = ∏ i ∈ T, ((-b i j) + a i j) :=
    prod_congr rfl fun i _ => by ring
  rw [hsub, Finset.prod_add]
  refine sum_congr rfl fun S hS => ?_
  have hST : S ⊆ T := mem_powerset.mp hS
  rw [Finset.prod_neg]
  have hsplit : ∏ i ∈ T, (S.piecewise b a) i j =
      (∏ i ∈ S, b i j) * ∏ i ∈ T \ S, a i j := by
    rw [← Finset.prod_sdiff hST, mul_comm]
    refine congrArg₂ (· * ·)
      (prod_congr rfl fun i hi => by simp [Finset.piecewise, hi])
      (prod_congr rfl fun i hi => by
        have hni : i ∉ S := (mem_sdiff.mp hi).2
        simp [Finset.piecewise, hni])
  rw [hsplit]
  ring

/-- Every complex additive character on a finite field satisfies `star (ψ x) = ψ (-x)`. -/
private theorem addChar_star_eq_neg {F : Type*} [Field F] [Finite F] (ψ : AddChar F ℂ) (x : F) :
    star (ψ x) = ψ (-x) := by
  have hchar : 0 < ringChar F := ringChar_pos_of_finite_field F
  rw [← starRingEnd_apply, AddChar.starComp_apply hchar, AddChar.inv_apply]

/-- For a nontrivial additive character `χ = ψ.mulShift a₀` (`a₀ ≠ 0`) on `F`, the exponential
sum of `gipField` over any cylinder intersection `S` satisfies the `(k - 1)`-step cube bound. -/
private theorem gipField_char_expect_pow_le {F : Type*} [Field F] [Fintype F] {k r : ℕ} (hk : 0 < k)
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) {a₀ : F} (ha₀ : a₀ ≠ 0)
    (φ : ∀ i : Fin k, NOF.View (fun _ : Fin k => Fin r → F) i → Bool) :
    ‖𝔼 x : Fin k → Fin r → F,
        ψ (a₀ * gipField x) *
          (if x ∈ NOF.cylinderIntersection φ then (1 : ℂ) else 0)‖ ^ (2 ^ (k - 1)) ≤
      (1 - (1 - (Fintype.card F : ℝ)⁻¹) ^ (k - 1)) ^ r := by
  classical
  let i₀ : Fin k := ⟨0, hk⟩
  let T : Finset (Fin k) := Finset.univ.erase i₀
  have hi₀ : i₀ ∉ T := notMem_erase i₀ Finset.univ
  have hcardT : T.card = k - 1 := by simp [T]
  let g (i : Fin k) (x : Fin k → Fin r → F) : ℂ :=
    if φ i (NOF.view i x) = true then 1 else 0
  have hind (x : Fin k → Fin r → F) :
      (if x ∈ NOF.cylinderIntersection φ then (1 : ℂ) else 0) =
        g i₀ x * ∏ i ∈ T, g i x := by
    dsimp only [T]
    rw [Finset.mul_prod_erase Finset.univ (fun i => g i x) (mem_univ i₀)]
    by_cases hx : x ∈ NOF.cylinderIntersection φ
    · rw [ite_eq_left hx, prod_eq_one fun i _ => ite_eq_left (NOF.mem_cylinderIntersection.mp hx i)]
    · rw [ite_eq_right hx]
      obtain ⟨i, hi⟩ := not_forall.mp (NOF.mem_cylinderIntersection.not.mp hx)
      exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
  have hLHS : 𝔼 x : Fin k → Fin r → F,
        ψ (a₀ * gipField x) * (if x ∈ NOF.cylinderIntersection φ then (1 : ℂ) else 0) =
      𝔼 x : Fin k → Fin r → F, ψ (a₀ * gipField x) * g i₀ x * ∏ i ∈ T, g i x := by
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [hind x, mul_assoc]
  rw [hLHS, ← hcardT]
  have hcube := pow_norm_expect_mul_prod_le i₀ T hi₀
    (fun x => ψ (a₀ * gipField x)) g
    (fun i _ x e => by simp [g, NOF.view_update_self])
    (fun i _ x => by dsimp only [g]; split_ifs <;> simp)
  refine hcube.trans ?_
  -- Evaluate the inner character average over `e : Fin r → F`.
  have hinner (a b : Fin k → Fin r → F) :
      ‖𝔼 e : Fin r → F, ∏ S ∈ T.powerset,
          conjIfOdd S.card (ψ (a₀ * gipField (update (S.piecewise b a) i₀ e)))‖ =
      ∏ j : Fin r, if (∏ i ∈ T, (a i j - b i j)) = 0 then (1 : ℝ) else 0 := by
    have hprod (e : Fin r → F) :
        ∏ S ∈ T.powerset, conjIfOdd S.card (ψ (a₀ * gipField (update (S.piecewise b a) i₀ e))) =
        ∏ j : Fin r, ψ (a₀ * ((∏ i ∈ T, (a i j - b i j)) * e j)) := by
      have hconj (S : Finset (Fin k)) :
          conjIfOdd S.card (ψ (a₀ * gipField (update (S.piecewise b a) i₀ e))) =
          ψ (a₀ * ((-1 : F) ^ S.card * gipField (update (S.piecewise b a) i₀ e))) := by
        unfold conjIfOdd
        by_cases hev : Even S.card
        · simp [hev, hev.neg_one_pow]
        · have hodd : Odd S.card := Nat.not_even_iff_odd.mp hev
          simp [hev, hodd.neg_one_pow, addChar_star_eq_neg]
      have hsum_prod : ∀ {α : Type} (s : Finset α) (f : α → F),
          ψ (∑ x ∈ s, f x) = ∏ x ∈ s, ψ (f x) := fun s f => by
        induction s using Finset.induction_on with
        | empty => simp [AddChar.map_zero_eq_one]
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
      rw [prod_congr rfl fun S _ => hconj S, ← hsum_prod T.powerset, ← Finset.mul_sum,
        gipField_cube_alternating_sum i₀ a b e, Finset.mul_sum, hsum_prod Finset.univ]
    rw [Finset.expect_congr rfl fun e _ => hprod e,
      ← Fintype.prod_expect (fun j u => ψ (a₀ * ((∏ i ∈ T, (a i j - b i j)) * u))),
      norm_prod]
    refine prod_congr rfl fun j _ => ?_
    set c : F := ∏ i ∈ T, (a i j - b i j)
    rw [Fintype.expect_eq_sum_div_card]
    have hsum : ∑ u : F, ψ (a₀ * (c * u)) = if c = 0 then (Fintype.card F : ℂ) else 0 := by
      have hcomm : ∑ u : F, ψ (a₀ * (c * u)) = ∑ u : F, ψ (u * (a₀ * c)) :=
        sum_congr rfl fun u _ => by ring_nf
      rw [hcomm, AddChar.sum_mulShift (a₀ * c) hψ]
      simp [mul_eq_zero, ha₀]
    rw [hsum]
    by_cases hc : c = 0
    · simp [hc]
    · simp [hc]
  simp only [hinner]
  -- Change variables `d = a - b` and factor over `j : Fin r`.
  have hshift :
      𝔼 a : Fin k → Fin r → F, 𝔼 b : Fin k → Fin r → F,
        ∏ j : Fin r, (if (∏ i ∈ T, (a i j - b i j)) = 0 then (1 : ℝ) else 0) =
      𝔼 d : Fin k → Fin r → F,
        ∏ j : Fin r, (if (∏ i ∈ T, d i j) = 0 then (1 : ℝ) else 0) := by
    rw [Finset.expect_comm]
    have heq (b : Fin k → Fin r → F) :
        𝔼 a : Fin k → Fin r → F,
          ∏ j : Fin r, (if (∏ i ∈ T, (a i j - b i j)) = 0 then (1 : ℝ) else 0) =
        𝔼 d : Fin k → Fin r → F,
          ∏ j : Fin r, (if (∏ i ∈ T, d i j) = 0 then (1 : ℝ) else 0) := by
      exact Fintype.expect_equiv (Equiv.subRight b) _ _ fun _ => rfl
    rw [Finset.expect_congr rfl fun b _ => heq b, Fintype.expect_const]
  rw [hshift]
  have hfactor :
      𝔼 d : Fin k → Fin r → F,
        ∏ j : Fin r, (if (∏ i ∈ T, d i j) = 0 then (1 : ℝ) else 0) =
      (𝔼 v : Fin k → F, if (∏ i ∈ T, v i) = 0 then (1 : ℝ) else 0) ^ r := by
    rw [Fintype.expect_equiv (Equiv.piComm fun (_ : Fin k) (_ : Fin r) => F)
      (fun d : Fin k → Fin r → F => ∏ j : Fin r, if (∏ i ∈ T, d i j) = 0 then (1 : ℝ) else 0)
      (fun d' : Fin r → Fin k → F => ∏ j : Fin r, if (∏ i ∈ T, d' j i) = 0 then (1 : ℝ) else 0)
      (fun _ => rfl),
      ← Fintype.prod_expect (fun (_ : Fin r) (v : Fin k → F) =>
        if (∏ i ∈ T, v i) = 0 then (1 : ℝ) else 0),
      prod_const, card_univ, Fintype.card_fin]
  rw [hfactor]
  -- Evaluate `Pr_v[∏_{i ∈ T} v i = 0] = 1 - (1 - 1 / |F|)^|T|`.
  have hone :
      𝔼 v : Fin k → F, (if (∏ i ∈ T, v i) = 0 then (1 : ℝ) else 0) =
        1 - (1 - (Fintype.card F : ℝ)⁻¹) ^ T.card := by
    have hcomp (v : Fin k → F) :
        (if (∏ i ∈ T, v i) = 0 then (1 : ℝ) else 0) =
        1 - ∏ i : Fin k, (if i ∈ T then (if v i ≠ 0 then (1 : ℝ) else 0) else 1) := by
      by_cases hz : ∏ i ∈ T, v i = 0
      · rw [ite_eq_left hz]
        obtain ⟨i, hiT, hvi⟩ := Finset.prod_eq_zero_iff.mp hz
        have hp0 : ∏ i' : Fin k, (if i' ∈ T then (if v i' ≠ 0 then (1 : ℝ) else 0) else 1) = 0 :=
          Finset.prod_eq_zero (mem_univ i) (by simp [hiT, hvi])
        rw [hp0, sub_zero]
      · rw [ite_eq_right hz]
        have hnz : ∀ i ∈ T, v i ≠ 0 := fun i hi => fun h0 =>
          hz (Finset.prod_eq_zero hi h0)
        have hp1 : ∏ i : Fin k, (if i ∈ T then (if v i ≠ 0 then (1 : ℝ) else 0) else 1) = 1 :=
          prod_eq_one fun i _ => by
            by_cases hi : i ∈ T
            · simp [hi, hnz i hi]
            · simp [hi]
        rw [hp1, sub_self]
    rw [Finset.expect_congr rfl fun v _ => hcomp v, Finset.expect_sub_distrib,
      Fintype.expect_const, ← Fintype.prod_expect
        (fun i (u : F) => if i ∈ T then (if u ≠ 0 then (1 : ℝ) else 0) else 1)]
    congr 1
    have hcoord (i : Fin k) :
        (𝔼 u : F, if i ∈ T then (if u ≠ 0 then (1 : ℝ) else 0) else 1) =
        if i ∈ T then 1 - (Fintype.card F : ℝ)⁻¹ else 1 := by
      by_cases hi : i ∈ T
      · simp only [hi, ↓reduceIte]
        have hnz (u : F) : (if u ≠ 0 then (1 : ℝ) else 0) = 1 - (if u = 0 then 1 else 0) := by
          by_cases hu : u = 0 <;> simp [hu]
        rw [Finset.expect_congr rfl fun u _ => hnz u, Finset.expect_sub_distrib,
          Fintype.expect_const, Fintype.expect_eq_sum_div_card]
        simp [div_eq_mul_inv]
      · simp [hi]
    rw [prod_congr rfl fun i _ => hcoord i, ← prod_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, prod_const]
  rw [hone]

/-- Unnormalized cylinder-intersection uniformity bound for `gipField`: for any finite field `F`
of cardinality `q`, any `k ≥ 1`, `r ≥ 2 ^ (k + 1)`, any cylinder intersection `S ⊆ (F^r)^k`,
and any `v : F`,
`μ(S ∩ gipField⁻¹(v)) ≤ μ(S) / q + (k / q) ^ 4`. -/
theorem gipField_cylinderIntersection_mass_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k r : ℕ} (hk : 0 < k) (hr : 2 ^ (k + 1) ≤ r)
    (φ : ∀ i : Fin k, NOF.View (fun _ : Fin k => Fin r → F) i → Bool) (v : F) :
    (𝔼 x : Fin k → Fin r → F,
        if x ∈ NOF.cylinderIntersection φ ∧ gipField x = v then (1 : ℝ) else 0) ≤
      (𝔼 x : Fin k → Fin r → F,
        if x ∈ NOF.cylinderIntersection φ then (1 : ℝ) else 0) / (Fintype.card F : ℝ) +
      ((k : ℝ) / (Fintype.card F : ℝ)) ^ 4 := by
  set q : ℕ := Fintype.card F
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- If `k / q ≥ 1`, the `(k / q) ^ 4` term alone is at least `1`.
  by_cases hkq : (1 : ℝ) ≤ (k : ℝ) / (q : ℝ)
  · have hle1 : (𝔼 x : Fin k → Fin r → F,
        if x ∈ NOF.cylinderIntersection φ ∧ gipField x = v then (1 : ℝ) else 0) ≤ 1 :=
      Finset.expect_le Finset.univ_nonempty fun _ _ => by split_ifs <;> norm_num
    have hpow : (1 : ℝ) ≤ ((k : ℝ) / (q : ℝ)) ^ 4 := one_le_pow₀ hkq
    have hnonneg : 0 ≤ (𝔼 x : Fin k → Fin r → F,
        if x ∈ NOF.cylinderIntersection φ then (1 : ℝ) else 0) / (q : ℝ) :=
      div_nonneg (Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num) hq_pos.le
    linarith
  push Not at hkq
  obtain ⟨ψ, hψ⟩ := exists_primitive_addChar F
  -- Fourier expansion of the indicator `1_{gipField x = v}` over `F`.
  have hfour (x : Fin k → Fin r → F) :
      (if x ∈ NOF.cylinderIntersection φ ∧ gipField x = v then (1 : ℂ) else 0) =
      (q : ℂ)⁻¹ * (if x ∈ NOF.cylinderIntersection φ then (1 : ℂ) else 0) +
      (q : ℂ)⁻¹ * ∑ a ∈ Finset.univ.erase (0 : F),
        ψ (-(a * v)) * (ψ (a * gipField x) *
          (if x ∈ NOF.cylinderIntersection φ then (1 : ℂ) else 0)) := by
    have hind : (if gipField x = v then (1 : ℂ) else 0) =
        (q : ℂ)⁻¹ * ∑ a : F, ψ (a * (gipField x - v)) := by
      have hsum := AddChar.sum_mulShift (gipField x - v) hψ
      rw [hsum]
      by_cases hgv : gipField x = v
      · simp only [hgv, ↓reduceIte, sub_self]
        change (1 : ℂ) = (q : ℂ)⁻¹ * (q : ℂ)
        exact (inv_mul_cancel₀ hq_ne).symm
      · have hne : gipField x - v ≠ 0 := sub_ne_zero.mpr hgv
        simp [hgv, hne]
    have hsplit : (if x ∈ NOF.cylinderIntersection φ ∧ gipField x = v then (1 : ℂ) else 0) =
        (if gipField x = v then (1 : ℂ) else 0) *
          (if x ∈ NOF.cylinderIntersection φ then (1 : ℂ) else 0) := by
      by_cases h1 : x ∈ NOF.cylinderIntersection φ <;> by_cases h2 : gipField x = v <;>
        simp [h1, h2]
    let ind : ℂ := if x ∈ NOF.cylinderIntersection φ then 1 else 0
    change (if x ∈ NOF.cylinderIntersection φ ∧ gipField x = v then (1 : ℂ) else 0) =
      (q : ℂ)⁻¹ * ind + (q : ℂ)⁻¹ * ∑ a ∈ Finset.univ.erase (0 : F),
        ψ (-(a * v)) * (ψ (a * gipField x) * ind)
    calc (if x ∈ NOF.cylinderIntersection φ ∧ gipField x = v then (1 : ℂ) else 0)
        = ((q : ℂ)⁻¹ * ∑ a : F, ψ (a * (gipField x - v))) * ind := by rw [hsplit, hind]
      _ = ((q : ℂ)⁻¹ * (1 + ∑ a ∈ Finset.univ.erase (0 : F),
            ψ (-(a * v)) * ψ (a * gipField x))) * ind := by
          rw [← Finset.add_sum_erase Finset.univ _ (mem_univ (0 : F)), zero_mul,
            AddChar.map_zero_eq_one]
          congr 3
          refine sum_congr rfl fun a _ => ?_
          rw [mul_sub, sub_eq_neg_add, AddChar.map_add_eq_mul]
      _ = (q : ℂ)⁻¹ * ind + (q : ℂ)⁻¹ * ∑ a ∈ Finset.univ.erase (0 : F),
            ψ (-(a * v)) * (ψ (a * gipField x) * ind) := by
          rw [mul_add, add_mul, mul_one, mul_assoc, Finset.sum_mul]
          congr 2
          refine sum_congr rfl fun a _ => by ring
  -- Average over `x` and bound each nontrivial character term.
  have hchar_bound (a : F) (ha : a ≠ 0) :
      ‖𝔼 x : Fin k → Fin r → F,
        ψ (a * gipField x) * (if x ∈ NOF.cylinderIntersection φ then (1 : ℂ) else 0)‖ ≤
      ((k : ℝ) / (q : ℝ)) ^ 4 := by
    have hbase := gipField_char_expect_pow_le hk ψ hψ ha φ
    have hbern : 1 - (1 - (q : ℝ)⁻¹) ^ (k - 1) ≤ (k : ℝ) / (q : ℝ) := by
      have h1 : 1 - ((k - 1 : ℕ) : ℝ) * (q : ℝ)⁻¹ ≤ (1 - (q : ℝ)⁻¹) ^ (k - 1) := by
        have hqge1 : (1 : ℝ) ≤ q := by exact_mod_cast Fintype.card_pos (α := F)
        have hinv : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hqge1
        have hneg : (-2 : ℝ) ≤ -(q : ℝ)⁻¹ := by linarith
        simpa [sub_eq_add_neg, neg_mul] using one_add_mul_le_pow hneg (k - 1)
      have hksub : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      have hstep : ((k - 1 : ℕ) : ℝ) * (q : ℝ)⁻¹ ≤ (k : ℝ) / (q : ℝ) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hksub (by positivity)
      linarith
    have hnonneg : 0 ≤ 1 - (1 - (q : ℝ)⁻¹) ^ (k - 1) := by
      have hle1 : 1 - (q : ℝ)⁻¹ ≤ 1 := by linarith [inv_pos.mpr hq_pos]
      have h0 : 0 ≤ 1 - (q : ℝ)⁻¹ := by
        have hqge1 : (1 : ℝ) ≤ q := by exact_mod_cast Fintype.card_pos (α := F)
        linarith [inv_le_one_of_one_le₀ hqge1]
      linarith [pow_le_one₀ h0 hle1 (n := k - 1)]
    have hexp_le : 4 * 2 ^ (k - 1) ≤ r := by
      have hpow : 4 * 2 ^ (k - 1) = 2 ^ (k + 1) := by
        have hk1 : k + 1 = (k - 1) + 2 := by omega
        rw [hk1, pow_add]; ring
      omega
    have hpow_le : (1 - (1 - (q : ℝ)⁻¹) ^ (k - 1)) ^ r ≤
        (((k : ℝ) / (q : ℝ)) ^ 4) ^ (2 ^ (k - 1)) := by
      calc (1 - (1 - (q : ℝ)⁻¹) ^ (k - 1)) ^ r
          ≤ ((k : ℝ) / (q : ℝ)) ^ r := pow_le_pow_left₀ hnonneg hbern r
        _ ≤ ((k : ℝ) / (q : ℝ)) ^ (4 * 2 ^ (k - 1)) :=
            pow_le_pow_of_le_one (by positivity) hkq.le hexp_le
        _ = (((k : ℝ) / (q : ℝ)) ^ 4) ^ (2 ^ (k - 1)) := by rw [pow_mul]
    have hle := hbase.trans hpow_le
    by_contra hlt
    push Not at hlt
    have hstrict := pow_lt_pow_left₀ hlt (by positivity) (by positivity : 2 ^ (k - 1) ≠ 0)
    linarith
  have hnorm_psi (z : F) : ‖ψ z‖ = 1 := by
    have h1 : ‖ψ z‖ ^ 2 = 1 := by
      have hc : ((‖ψ z‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, starRingEnd_apply,
          addChar_star_eq_neg, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
      exact_mod_cast hc
    nlinarith [norm_nonneg (ψ z)]
  -- Convert the real expectation into the norm of its complex cast.
  have hre : ((𝔼 x : Fin k → Fin r → F,
        if x ∈ NOF.cylinderIntersection φ ∧ gipField x = v then (1 : ℝ) else 0 : ℝ) : ℂ) =
      (q : ℂ)⁻¹ * ((𝔼 x : Fin k → Fin r → F,
        if x ∈ NOF.cylinderIntersection φ then (1 : ℝ) else 0 : ℝ) : ℂ) +
      (q : ℂ)⁻¹ * ∑ a ∈ Finset.univ.erase (0 : F),
        ψ (-(a * v)) * (𝔼 x : Fin k → Fin r → F,
          ψ (a * gipField x) * (if x ∈ NOF.cylinderIntersection φ then (1 : ℂ) else 0)) := by
    have hcast1 : ((𝔼 x : Fin k → Fin r → F,
        if x ∈ NOF.cylinderIntersection φ ∧ gipField x = v then (1 : ℝ) else 0 : ℝ) : ℂ) =
        𝔼 x : Fin k → Fin r → F,
          if x ∈ NOF.cylinderIntersection φ ∧ gipField x = v then (1 : ℂ) else 0 := by
      simp only [Finset.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
        Complex.ofReal_natCast]
      congr 1
      refine sum_congr rfl fun x _ => by split_ifs <;> simp
    have hcast2 : ((𝔼 x : Fin k → Fin r → F,
        if x ∈ NOF.cylinderIntersection φ then (1 : ℝ) else 0 : ℝ) : ℂ) =
        𝔼 x : Fin k → Fin r → F,
          if x ∈ NOF.cylinderIntersection φ then (1 : ℂ) else 0 := by
      simp only [Finset.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
        Complex.ofReal_natCast]
      congr 1
      refine sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [hcast1, hcast2, Finset.expect_congr rfl fun x _ => hfour x, Finset.expect_add_distrib,
      ← Finset.mul_expect, ← Finset.mul_expect, Finset.expect_sum_comm]
    congr 2
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.mul_expect]
  have hLHS_nonneg : 0 ≤ 𝔼 x : Fin k → Fin r → F,
      if x ∈ NOF.cylinderIntersection φ ∧ gipField x = v then (1 : ℝ) else 0 :=
    Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num
  have hS_nonneg : 0 ≤ 𝔼 x : Fin k → Fin r → F,
      if x ∈ NOF.cylinderIntersection φ then (1 : ℝ) else 0 :=
    Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num
  calc (𝔼 x : Fin k → Fin r → F,
          if x ∈ NOF.cylinderIntersection φ ∧ gipField x = v then (1 : ℝ) else 0)
      = ‖((𝔼 x : Fin k → Fin r → F,
          if x ∈ NOF.cylinderIntersection φ ∧ gipField x = v then (1 : ℝ) else 0 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hLHS_nonneg]
    _ ≤ ‖(q : ℂ)⁻¹ * ((𝔼 x : Fin k → Fin r → F,
          if x ∈ NOF.cylinderIntersection φ then (1 : ℝ) else 0 : ℝ) : ℂ)‖ +
        ‖(q : ℂ)⁻¹ * ∑ a ∈ Finset.univ.erase (0 : F),
          ψ (-(a * v)) * (𝔼 x : Fin k → Fin r → F,
            ψ (a * gipField x) *
              (if x ∈ NOF.cylinderIntersection φ then (1 : ℂ) else 0))‖ := by
        rw [hre]; exact norm_add_le _ _
    _ ≤ (𝔼 x : Fin k → Fin r → F,
          if x ∈ NOF.cylinderIntersection φ then (1 : ℝ) else 0) / (q : ℝ) +
        (q : ℝ)⁻¹ * ∑ _a ∈ Finset.univ.erase (0 : F), ((k : ℝ) / (q : ℝ)) ^ 4 := by
        gcongr
        · rw [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
            Real.norm_of_nonneg hS_nonneg, div_eq_inv_mul]
        · rw [norm_mul, norm_inv, Complex.norm_natCast]
          gcongr
          refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
          rw [norm_mul, hnorm_psi, one_mul]
          exact hchar_bound a (mem_erase.mp ha).1
    _ ≤ (𝔼 x : Fin k → Fin r → F,
          if x ∈ NOF.cylinderIntersection φ then (1 : ℝ) else 0) / (q : ℝ) +
        ((k : ℝ) / (q : ℝ)) ^ 4 := by
        rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ (0 : F)), card_univ]
        have hratio : (q : ℝ)⁻¹ * ((q - 1 : ℕ) : ℝ) ≤ 1 := by
          have hle : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
          calc (q : ℝ)⁻¹ * ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ)⁻¹ * (q : ℝ) := by gcongr
            _ = 1 := inv_mul_cancel₀ hq_pos.ne'
        have hterm : (q : ℝ)⁻¹ * (((q - 1 : ℕ) : ℝ) * ((k : ℝ) / (q : ℝ)) ^ 4) ≤
            ((k : ℝ) / (q : ℝ)) ^ 4 := by
          rw [← mul_assoc]
          exact mul_le_of_le_one_left (by positivity) hratio
        linarith

/-- **Lemma `disperser`** (`QCCvsRCC.tex:19-24`, citing Yang–Zhang 2025):
for any finite field `F` of cardinality `q`, `k > 0`, `r ≥ 2 ^ (k + 1)`, and any cylinder
intersection `S ⊆ (F^r)^k` of size `|S| ≥ q ^ (r * k - 1)`, for every `v ∈ F`,
`Pr_{x ∈ S}[gipField x = v] ≤ 1 / q + q * (k / q) ^ 4`. -/
theorem gipField_disperser {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k r : ℕ}
    (hk : 0 < k) (hr : 2 ^ (k + 1) ≤ r)
    (S : Finset (Fin k → Fin r → F)) (hS : IsCylinderIntersection (S : Set (Fin k → Fin r → F)))
    (hcard : Fintype.card F ^ (r * k - 1) ≤ S.card) (v : F) :
    ((S.filter fun x => gipField x = v).card : ℝ) / (S.card : ℝ) ≤
      1 / (Fintype.card F : ℝ) +
        (Fintype.card F : ℝ) * ((k : ℝ) / (Fintype.card F : ℝ)) ^ 4 := by
  obtain ⟨φ, hφ⟩ := NOF.isCylinderIntersection_iff.mp hS
  have hmem (x : Fin k → Fin r → F) : x ∈ S ↔ x ∈ NOF.cylinderIntersection φ := by
    rw [← Finset.mem_coe, hφ]
  set q : ℕ := Fintype.card F
  have htot : Fintype.card (Fin k → Fin r → F) = q ^ (r * k) := by
    simp [q, ← pow_mul]
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  have hS_pos : (0 : ℝ) < S.card := by
    have : 0 < q ^ (r * k - 1) := pow_pos Fintype.card_pos _
    exact_mod_cast lt_of_lt_of_le this hcard
  have hmass := gipField_cylinderIntersection_mass_le hk hr φ v
  have hE1 : (𝔼 x : Fin k → Fin r → F,
        if x ∈ NOF.cylinderIntersection φ ∧ gipField x = v then (1 : ℝ) else 0) =
      ((S.filter fun x => gipField x = v).card : ℝ) / ((q : ℝ) ^ (r * k)) := by
    rw [Fintype.expect_eq_sum_div_card, htot]
    congr 1
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      congr 1
      apply congrArg Finset.card
      ext x
      simp [hmem]
    · push_cast; rfl
  have hE2 : (𝔼 x : Fin k → Fin r → F,
        if x ∈ NOF.cylinderIntersection φ then (1 : ℝ) else 0) =
      (S.card : ℝ) / ((q : ℝ) ^ (r * k)) := by
    rw [Fintype.expect_eq_sum_div_card, htot]
    congr 1
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      congr 1
      apply congrArg Finset.card
      ext x
      simp [hmem]
    · push_cast; rfl
  rw [hE1, hE2] at hmass
  have hmu_ge : (q : ℝ)⁻¹ ≤ (S.card : ℝ) / ((q : ℝ) ^ (r * k)) := by
    have hrk : 1 ≤ r * k := by
      have : 1 ≤ r := le_trans Nat.one_le_two_pow hr
      exact Nat.mul_pos this hk
    have hpow : (q : ℝ) ^ (r * k) = (q : ℝ) * (q : ℝ) ^ (r * k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hrk, pow_succ']
    rw [hpow, le_div_iff₀ (by positivity)]
    have hcardR : (q : ℝ) ^ (r * k - 1) ≤ (S.card : ℝ) := by exact_mod_cast hcard
    calc (q : ℝ)⁻¹ * ((q : ℝ) * (q : ℝ) ^ (r * k - 1))
        = (q : ℝ) ^ (r * k - 1) := by field_simp
      _ ≤ (S.card : ℝ) := hcardR
  have hdiv : ((S.filter fun x => gipField x = v).card : ℝ) / (S.card : ℝ) =
      (((S.filter fun x => gipField x = v).card : ℝ) / ((q : ℝ) ^ (r * k))) /
      ((S.card : ℝ) / ((q : ℝ) ^ (r * k))) := by
    field_simp
  rw [hdiv]
  have hmu_pos : 0 < (S.card : ℝ) / ((q : ℝ) ^ (r * k)) := by positivity
  calc (((S.filter fun x => gipField x = v).card : ℝ) / ((q : ℝ) ^ (r * k))) /
        ((S.card : ℝ) / ((q : ℝ) ^ (r * k)))
      ≤ (((S.card : ℝ) / ((q : ℝ) ^ (r * k))) / (q : ℝ) +
          ((k : ℝ) / (q : ℝ)) ^ 4) / ((S.card : ℝ) / ((q : ℝ) ^ (r * k))) :=
        div_le_div_of_nonneg_right hmass hmu_pos.le
    _ = 1 / (q : ℝ) + (((k : ℝ) / (q : ℝ)) ^ 4) / ((S.card : ℝ) / ((q : ℝ) ^ (r * k))) := by
        rw [add_div, div_div, mul_comm ((q : ℝ)), ← div_div, div_self hmu_pos.ne']
    _ ≤ 1 / (q : ℝ) + (q : ℝ) * ((k : ℝ) / (q : ℝ)) ^ 4 := by
        gcongr
        rw [div_le_iff₀ hmu_pos]
        calc ((k : ℝ) / (q : ℝ)) ^ 4
            = (q : ℝ) * ((k : ℝ) / (q : ℝ)) ^ 4 * (q : ℝ)⁻¹ := by field_simp
          _ ≤ (q : ℝ) * ((k : ℝ) / (q : ℝ)) ^ 4 * ((S.card : ℝ) / ((q : ℝ) ^ (r * k))) := by
              gcongr

end Disperser

/-! ### Explicit gadget function and Lemma `extractor` (`QCCvsRCC.tex:26-45`) -/

section Gadget

/-- Canonical bijection between `GaloisField 2 N` (`N > 0`) and `BitString N`. -/
noncomputable def galoisBitEquiv (N : ℕ) (hN : 0 < N) : GaloisField 2 N ≃ BitString N :=
  Classical.choice <| Finite.card_eq.mp <| by
    rw [GaloisField.card 2 N hN.ne', Nat.card_eq_fintype_card]
    simp

/-- Extract `r` field elements of `GaloisField 2 N` from the first `r * N` bits of a `BitString n`
(when `r * N ≤ n`), ignoring any trailing `n - r * N` bits. -/
noncomputable def extractBlocks {n r N : ℕ} (hN : 0 < N) (hfit : r * N ≤ n)
    (x : BitString n) : Fin r → GaloisField 2 N := fun j =>
  (galoisBitEquiv N hN).symm fun t : Fin N =>
    x ⟨j.val * N + t.val, by
      have h1 : j.val * N + t.val < (j.val + 1) * N := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (j.val + 1) * N ≤ r * N := Nat.mul_le_mul_right N j.isLt
      omega⟩

/-- Split a `BitString n` (`r * N ≤ n`) into its `r` blocks in `GaloisField 2 N` and its trailing
`n - r * N` bits. -/
noncomputable def splitBitString {n r N : ℕ} (hN : 0 < N) (hfit : r * N ≤ n) :
    BitString n ≃ (Fin r → GaloisField 2 N) × BitString (n - r * N) :=
  let eSplit : BitString n ≃ BitString (r * N) × BitString (n - r * N) :=
    { toFun := fun x =>
        (fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hfit⟩,
         fun i => x ⟨r * N + i.val, by omega⟩)
      invFun := fun pq i =>
        if h : i.val < r * N then pq.1 ⟨i.val, h⟩
        else pq.2 ⟨i.val - r * N, by omega⟩
      left_inv := fun x => by
        funext i
        by_cases h : i.val < r * N
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1; ext; dsimp only; omega
      right_inv := fun ⟨a, b⟩ => by
        ext i
        · simp [i.isLt]
        · have hnot : ¬ r * N + i.val < r * N := by omega
          simp [hnot] }
  let eBlocks : BitString (r * N) ≃ (Fin r → GaloisField 2 N) :=
    { toFun := fun x j =>
        (galoisBitEquiv N hN).symm fun t =>
          x ⟨j.val * N + t.val, by
            have h1 : j.val * N + t.val < (j.val + 1) * N := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right N j.isLt)⟩
      invFun := fun y i =>
        galoisBitEquiv N hN (y ⟨i.val / N, (Nat.div_lt_iff_lt_mul hN).mpr i.isLt⟩)
          ⟨i.val % N, Nat.mod_lt _ hN⟩
      left_inv := fun x => by
        funext i
        simp only [Equiv.apply_symm_apply]
        congr 1
        ext
        dsimp only
        rw [Nat.mul_comm, Nat.div_add_mod]
      right_inv := fun y => by
        funext j
        apply (galoisBitEquiv N hN).injective
        rw [Equiv.apply_symm_apply]
        funext t
        have hdiv : (j.val * N + t.val) / N = j.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt t.isLt, add_zero]
        have hmod : (j.val * N + t.val) % N = t.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
        simp [hdiv, hmod] }
  eSplit.trans (eBlocks.prodCongr (Equiv.refl _))

/-- Explicit gadget function `g : ({0,1}^n)^p → {0,1}^{n₀}` (`QCCvsRCC.tex:26`):
sets `N = n / 2 ^ (p + 1)` and `r = 2 ^ (p + 1)` (the `p`-party threshold `2 ^ (p + 1)` matching
`p = k - 1` gadget players), computes `GIP_{2^N, r}^p` over `GaloisField 2 N`, and outputs its
first `n₀` bits (`n₀ ≤ N`). -/
noncomputable def gadget (p n n₀ : ℕ) (hN : 0 < n / 2 ^ (p + 1))
    (hn₀ : n₀ ≤ n / 2 ^ (p + 1)) (x : Fin p → BitString n) : BitString n₀ :=
  let N := n / 2 ^ (p + 1)
  let r := 2 ^ (p + 1)
  let hfit : r * N ≤ n := Nat.mul_div_le n r
  let full : BitString N :=
    galoisBitEquiv N hN (gipField (fun i : Fin p => extractBlocks hN hfit (x i)))
  fun j : Fin n₀ => full ⟨j.val, lt_of_lt_of_le j.isLt hn₀⟩

/-- Number of full `N`-bit strings matching a fixed `n₀`-bit prefix (`n₀ ≤ N`) is `2 ^ (N - n₀)`. -/
private theorem card_prefix_fiber {N n₀ : ℕ} (hn₀ : n₀ ≤ N) (z : BitString n₀) :
    (Finset.univ.filter fun y : BitString N =>
      (fun j : Fin n₀ => y ⟨j.val, lt_of_lt_of_le j.isLt hn₀⟩) = z).card = 2 ^ (N - n₀) := by
  let e : {y : BitString N // (fun j : Fin n₀ => y ⟨j.val, lt_of_lt_of_le j.isLt hn₀⟩) = z} ≃
      BitString (N - n₀) :=
    { toFun := fun y i => y.1 ⟨n₀ + i.val, by omega⟩
      invFun := fun tail =>
        ⟨fun i => if h : i.val < n₀ then z ⟨i.val, h⟩ else tail ⟨i.val - n₀, by omega⟩, by
          funext j; simp [j.isLt]⟩
      left_inv := fun ⟨y, hy⟩ => by
        ext i
        by_cases h : i.val < n₀
        · simp only [h, ↓reduceDIte]
          have := congrFun hy ⟨i.val, h⟩
          simpa using this.symm
        · simp only [h, ↓reduceDIte]
          congr 1; ext; dsimp only; omega
      right_inv := fun tail => by
        funext i
        have hnot : ¬ n₀ + i.val < n₀ := by omega
        simp [hnot] }
  rw [← Fintype.card_coe, Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp) |>.trans
    (Fintype.card_congr e)]
  simp

private theorem four_mul_le_two_pow_succ (p : ℕ) (hp : 1 ≤ p) : 4 * p ≤ 2 ^ (p + 1) := by
  induction p with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero => norm_num
      | succ m' =>
          have hih : 4 * (m' + 1) ≤ 2 ^ (m' + 2) := ih (by omega)
          have h4 : 4 ≤ 2 ^ (m' + 2) := by
            rw [pow_add]
            have := Nat.one_le_two_pow (n := m')
            omega
          calc 4 * (m' + 1 + 1) = 4 * (m' + 1) + 4 := by ring
            _ ≤ 2 ^ (m' + 2) + 2 ^ (m' + 2) := Nat.add_le_add hih h4
            _ = 2 ^ (m' + 1 + 1 + 1) := by rw [pow_succ]; ring

/-- Arithmetic sufficiency of `k ≤ (log₂ n) / 2` (i.e. `2 ^ (2 * (p + 1)) ≤ n`): implies
`p ^ 4 ≤ 2 ^ (n / 2 ^ (p + 1))` for all `p ≥ 1`. -/
theorem pow_four_le_two_pow_div {p n : ℕ} (hp : 1 ≤ p) (hkn : 2 ^ (2 * (p + 1)) ≤ n) :
    p ^ 4 ≤ 2 ^ (n / 2 ^ (p + 1)) := by
  have hN : 2 ^ (p + 1) ≤ n / 2 ^ (p + 1) := by
    rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add,
      show p + 1 + (p + 1) = 2 * (p + 1) by omega]
    exact hkn
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) hN)
  have h4p : 4 * p ≤ 2 ^ (p + 1) := four_mul_le_two_pow_succ p hp
  have hp2p : p ≤ 2 ^ p := Nat.lt_two_pow_self.le
  calc p ^ 4 ≤ (2 ^ p) ^ 4 := Nat.pow_le_pow_left hp2p 4
    _ = 2 ^ (4 * p) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (2 ^ (p + 1)) := Nat.pow_le_pow_right (by norm_num) h4p

/-- **Lemma `extractor`** (`QCCvsRCC.tex:28-45`):
for any cylinder intersection `S ⊆ ({0,1}^n)^p` of size `|S| ≥ 2 ^ (n * p - N)` (where
`N = n / 2 ^ (p + 1)`, `p ≥ 1`, `p ^ 4 ≤ 2 ^ N`, `n₀ ≤ N`) and any `z ∈ {0,1}^{n₀}`,
`Pr_{x ∈ S}[gadget x = z] ≤ 2 ^ (-n₀) + 2 ^ (-2 * n₀)`. -/
theorem gadget_extractor {p n n₀ : ℕ} (hp : 1 ≤ p) (hN : 0 < n / 2 ^ (p + 1))
    (hp4 : p ^ 4 ≤ 2 ^ (n / 2 ^ (p + 1))) (hn₀ : n₀ ≤ n / 2 ^ (p + 1))
    (S : Finset (Fin p → BitString n))
    (hS : IsCylinderIntersection (S : Set (Fin p → BitString n)))
    (hcard : 2 ^ (n * p - n / 2 ^ (p + 1)) ≤ S.card) (z : BitString n₀) :
    ((S.filter fun x => gadget p n n₀ hN hn₀ x = z).card : ℝ) / (S.card : ℝ) ≤
      (2 : ℝ) ^ (-(n₀ : ℤ)) + (2 : ℝ) ^ (-(2 * n₀ : ℤ)) := by
  classical
  set N := n / 2 ^ (p + 1)
  set r := 2 ^ (p + 1)
  have hfit : r * N ≤ n := Nat.mul_div_le n r
  obtain ⟨φ, hφ⟩ := NOF.isCylinderIntersection_iff.mp hS
  have hmem (x : Fin p → BitString n) : x ∈ S ↔ x ∈ NOF.cylinderIntersection φ := by
    rw [← Finset.mem_coe, hφ]
  let : Fintype (GaloisField 2 N) := Fintype.ofFinite (GaloisField 2 N)
  have hcardF : Fintype.card (GaloisField 2 N) = 2 ^ N := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 N hN.ne']
  -- Reindex each player's `BitString n` into `(Fin r → GaloisField 2 N) × BitString (n - r * N)`.
  let ePlayer : BitString n ≃ (Fin r → GaloisField 2 N) × BitString (n - r * N) :=
    splitBitString hN hfit
  let eAll : (Fin p → BitString n) ≃
      (Fin p → Fin r → GaloisField 2 N) × (Fin p → BitString (n - r * N)) :=
    (Equiv.piCongrRight fun _ => ePlayer).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  -- For any fixed full field value `y : GaloisField 2 N`, bound `Pr_{x ∈ S}[gip x = y]`.
  have hpoint (y : GaloisField 2 N) :
      ((S.filter fun x => gipField (fun i => extractBlocks hN hfit (x i)) = y).card : ℝ) /
        (S.card : ℝ) ≤
      (2 : ℝ) ^ (-(N : ℤ)) + (2 : ℝ) ^ (-(2 * N : ℤ)) := by
    have hslice (tail : Fin p → BitString (n - r * N)) :
        (𝔼 head : Fin p → Fin r → GaloisField 2 N,
          if eAll.symm (head, tail) ∈ NOF.cylinderIntersection φ ∧ gipField head = y
          then (1 : ℝ) else 0) ≤
        (𝔼 head : Fin p → Fin r → GaloisField 2 N,
          if eAll.symm (head, tail) ∈ NOF.cylinderIntersection φ then (1 : ℝ) else 0) /
            (Fintype.card (GaloisField 2 N) : ℝ) +
          ((p : ℝ) / (Fintype.card (GaloisField 2 N) : ℝ)) ^ 4 := by
      let φt : ∀ i : Fin p, NOF.View (fun _ : Fin p => Fin r → GaloisField 2 N) i → Bool :=
        fun i vHead =>
          φ i fun j => ePlayer.symm (vHead j, tail j.1)
      have hslice_mem (head : Fin p → Fin r → GaloisField 2 N) :
          eAll.symm (head, tail) ∈ NOF.cylinderIntersection φ ↔
            head ∈ NOF.cylinderIntersection φt := by
        simp only [NOF.mem_cylinderIntersection, φt]
        exact forall_congr' fun _ => Iff.rfl
      simpa only [hslice_mem] using
        gipField_cylinderIntersection_mass_le (F := GaloisField 2 N) hp (le_refl r) φt y
    have havg :
        (𝔼 x : Fin p → BitString n,
          if x ∈ NOF.cylinderIntersection φ ∧
            gipField (fun i => extractBlocks hN hfit (x i)) = y then (1 : ℝ) else 0) ≤
        (𝔼 x : Fin p → BitString n,
          if x ∈ NOF.cylinderIntersection φ then (1 : ℝ) else 0) /
            (Fintype.card (GaloisField 2 N) : ℝ) +
        ((p : ℝ) / (Fintype.card (GaloisField 2 N) : ℝ)) ^ 4 := by
      have hE1 :
          (𝔼 x : Fin p → BitString n,
            if x ∈ NOF.cylinderIntersection φ ∧
              gipField (fun i => extractBlocks hN hfit (x i)) = y then (1 : ℝ) else 0) =
          𝔼 tail : Fin p → BitString (n - r * N), 𝔼 head : Fin p → Fin r → GaloisField 2 N,
            if eAll.symm (head, tail) ∈ NOF.cylinderIntersection φ ∧ gipField head = y
            then (1 : ℝ) else 0 := by
        rw [Fintype.expect_equiv eAll _ (fun ht =>
          if eAll.symm ht ∈ NOF.cylinderIntersection φ ∧ gipField ht.1 = y then (1 : ℝ) else 0)]
        · rw [Fintype.expect_prod_type, Finset.expect_comm]
        · intro x
          have h1 : (eAll x).1 = fun i => extractBlocks hN hfit (x i) := rfl
          simp [h1]
      have hE2 :
          (𝔼 x : Fin p → BitString n,
            if x ∈ NOF.cylinderIntersection φ then (1 : ℝ) else 0) =
          𝔼 tail : Fin p → BitString (n - r * N), 𝔼 head : Fin p → Fin r → GaloisField 2 N,
            if eAll.symm (head, tail) ∈ NOF.cylinderIntersection φ then (1 : ℝ) else 0 := by
        rw [Fintype.expect_equiv eAll _ (fun ht =>
          if eAll.symm ht ∈ NOF.cylinderIntersection φ then (1 : ℝ) else 0)]
        · rw [Fintype.expect_prod_type, Finset.expect_comm]
        · intro x; simp
      rw [hE1, hE2]
      calc 𝔼 tail, 𝔼 head, (if eAll.symm (head, tail) ∈ NOF.cylinderIntersection φ ∧
              gipField head = y then (1 : ℝ) else 0)
          ≤ 𝔼 tail, ((𝔼 head, if eAll.symm (head, tail) ∈ NOF.cylinderIntersection φ
              then (1 : ℝ) else 0) / (Fintype.card (GaloisField 2 N) : ℝ) +
              ((p : ℝ) / (Fintype.card (GaloisField 2 N) : ℝ)) ^ 4) :=
            Finset.expect_le_expect fun tail _ => hslice tail
        _ = (𝔼 tail, 𝔼 head, if eAll.symm (head, tail) ∈ NOF.cylinderIntersection φ
              then (1 : ℝ) else 0) / (Fintype.card (GaloisField 2 N) : ℝ) +
              ((p : ℝ) / (Fintype.card (GaloisField 2 N) : ℝ)) ^ 4 := by
            rw [Finset.expect_add_distrib, Fintype.expect_const, Finset.expect_div]
    -- Convert expectations to cardinalities and divide by `μ(S) ≥ 2 ^ (-N)`.
    have htot : Fintype.card (Fin p → BitString n) = 2 ^ (n * p) := by
      simp [← pow_mul]
    have hmu1 : (𝔼 x : Fin p → BitString n,
          if x ∈ NOF.cylinderIntersection φ ∧
            gipField (fun i => extractBlocks hN hfit (x i)) = y then (1 : ℝ) else 0) =
        ((S.filter fun x => gipField (fun i => extractBlocks hN hfit (x i)) = y).card : ℝ) /
          ((2 : ℝ) ^ (n * p)) := by
      rw [Fintype.expect_eq_sum_div_card, htot]
      congr 1
      · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        congr 1
        apply congrArg Finset.card
        ext x
        simp [hmem]
      · push_cast; rfl
    have hmu2 : (𝔼 x : Fin p → BitString n,
          if x ∈ NOF.cylinderIntersection φ then (1 : ℝ) else 0) =
        (S.card : ℝ) / ((2 : ℝ) ^ (n * p)) := by
      rw [Fintype.expect_eq_sum_div_card, htot]
      congr 1
      · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        congr 1
        apply congrArg Finset.card
        ext x
        simp [hmem]
      · push_cast; rfl
    rw [hmu1, hmu2, hcardF] at havg
    have hNle : N ≤ n * p := by
      have h1 : N ≤ r * N := Nat.le_mul_of_pos_left N (by positivity)
      have h2 : n ≤ n * p := Nat.le_mul_of_pos_right n hp
      omega
    have hS_pos : (0 : ℝ) < S.card := by
      have : 0 < 2 ^ (n * p - N) := by positivity
      exact_mod_cast lt_of_lt_of_le this hcard
    have hmu_ge : ((2 : ℝ) ^ N)⁻¹ ≤ (S.card : ℝ) / ((2 : ℝ) ^ (n * p)) := by
      rw [le_div_iff₀ (by positivity)]
      have hsplit : (2 : ℝ) ^ (n * p) = (2 : ℝ) ^ N * (2 : ℝ) ^ (n * p - N) := by
        rw [← pow_add, Nat.add_sub_of_le hNle]
      rw [hsplit]
      have hcardR : (2 : ℝ) ^ (n * p - N) ≤ (S.card : ℝ) := by exact_mod_cast hcard
      calc ((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ N * (2 : ℝ) ^ (n * p - N))
          = (2 : ℝ) ^ (n * p - N) := by field_simp
        _ ≤ (S.card : ℝ) := hcardR
    have hmu_pos : 0 < (S.card : ℝ) / ((2 : ℝ) ^ (n * p)) := by positivity
    have hdiv :
        ((S.filter fun x => gipField (fun i => extractBlocks hN hfit (x i)) = y).card : ℝ) /
          (S.card : ℝ) =
        (((S.filter fun x => gipField (fun i => extractBlocks hN hfit (x i)) = y).card : ℝ) /
          ((2 : ℝ) ^ (n * p))) / ((S.card : ℝ) / ((2 : ℝ) ^ (n * p))) := by
      field_simp
    rw [hdiv]
    have hp4R : (p : ℝ) ^ 4 ≤ (2 : ℝ) ^ N := by exact_mod_cast hp4
    calc (((S.filter fun x => gipField (fun i => extractBlocks hN hfit (x i)) = y).card : ℝ) /
            ((2 : ℝ) ^ (n * p))) / ((S.card : ℝ) / ((2 : ℝ) ^ (n * p)))
        ≤ (((S.card : ℝ) / ((2 : ℝ) ^ (n * p))) / ((2 ^ N : ℕ) : ℝ) +
            ((p : ℝ) / ((2 ^ N : ℕ) : ℝ)) ^ 4) / ((S.card : ℝ) / ((2 : ℝ) ^ (n * p))) :=
          div_le_div_of_nonneg_right havg hmu_pos.le
      _ = ((2 : ℝ) ^ N)⁻¹ + (((p : ℝ) / ((2 : ℝ) ^ N)) ^ 4) /
            ((S.card : ℝ) / ((2 : ℝ) ^ (n * p))) := by
          push_cast
          rw [add_div, div_div, mul_comm ((2 : ℝ) ^ N), ← div_div, div_self hmu_pos.ne', one_div]
      _ ≤ ((2 : ℝ) ^ N)⁻¹ + (2 : ℝ) ^ N * ((p : ℝ) / ((2 : ℝ) ^ N)) ^ 4 := by
          gcongr
          rw [div_le_iff₀ hmu_pos]
          calc ((p : ℝ) / ((2 : ℝ) ^ N)) ^ 4
              = (2 : ℝ) ^ N * ((p : ℝ) / ((2 : ℝ) ^ N)) ^ 4 * ((2 : ℝ) ^ N)⁻¹ := by field_simp
            _ ≤ (2 : ℝ) ^ N * ((p : ℝ) / ((2 : ℝ) ^ N)) ^ 4 *
                  ((S.card : ℝ) / ((2 : ℝ) ^ (n * p))) := by gcongr
      _ ≤ (2 : ℝ) ^ (-(N : ℤ)) + (2 : ℝ) ^ (-(2 * N : ℤ)) := by
          rw [zpow_neg, zpow_natCast, show -(2 * (N : ℤ)) = -((2 * N : ℕ) : ℤ) by push_cast; rfl,
            zpow_neg, zpow_natCast, div_pow]
          gcongr
          rw [show (2 : ℝ) ^ (2 * N) = (2 : ℝ) ^ N * (2 : ℝ) ^ N by rw [two_mul, pow_add]]
          have hpow4 : ((2 : ℝ) ^ N) ^ 4 =
              (2 : ℝ) ^ N * ((2 : ℝ) ^ N * ((2 : ℝ) ^ N * (2 : ℝ) ^ N)) := by ring
          rw [hpow4, mul_div_assoc', inv_eq_one_div,
            div_le_div_iff₀ (by positivity) (by positivity)]
          have hstep : (2 : ℝ) ^ N * (p : ℝ) ^ 4 * ((2 : ℝ) ^ N * (2 : ℝ) ^ N) ≤
              (2 : ℝ) ^ N * (2 : ℝ) ^ N * ((2 : ℝ) ^ N * (2 : ℝ) ^ N) := by gcongr
          linarith
  -- Sum over all `2 ^ (N - n₀)` full `N`-bit outputs matching the prefix `z`.
  let matching : Finset (GaloisField 2 N) :=
    Finset.univ.filter fun y : GaloisField 2 N =>
      (fun j : Fin n₀ => galoisBitEquiv N hN y ⟨j.val, lt_of_lt_of_le j.isLt hn₀⟩) = z
  have hmatch_card : matching.card = 2 ^ (N - n₀) := by
    have hmap := Finset.card_map (galoisBitEquiv N hN).toEmbedding (s := matching)
    have heq : matching.map (galoisBitEquiv N hN).toEmbedding =
        Finset.univ.filter fun b : BitString N =>
          (fun j : Fin n₀ => b ⟨j.val, lt_of_lt_of_le j.isLt hn₀⟩) = z := by
      ext b
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply, matching]
      exact ⟨fun ⟨y, hy, hyb⟩ => hyb ▸ hy,
        fun hb => ⟨(galoisBitEquiv N hN).symm b, by simpa using hb, Equiv.apply_symm_apply _ _⟩⟩
    rw [← hmap, heq, card_prefix_fiber hn₀ z]
  have hfilter_eq :
      (S.filter fun x => gadget p n n₀ hN hn₀ x = z).card =
      ∑ y ∈ matching,
        (S.filter fun x => gipField (fun i => extractBlocks hN hfit (x i)) = y).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_biUnion, matching, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hxS, hgx⟩
        exact ⟨gipField (fun i => extractBlocks hN hfit (x i)), hgx, hxS, rfl⟩
      · rintro ⟨y, hy, hxS, hxy⟩
        exact ⟨hxS, by dsimp only [gadget]; rw [hxy]; exact hy⟩
    · intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  rw [hfilter_eq, Nat.cast_sum, Finset.sum_div]
  calc ∑ y ∈ matching,
        ((S.filter fun x => gipField (fun i => extractBlocks hN hfit (x i)) = y).card : ℝ) /
          (S.card : ℝ)
      ≤ ∑ _y ∈ matching, ((2 : ℝ) ^ (-(N : ℤ)) + (2 : ℝ) ^ (-(2 * N : ℤ))) :=
        sum_le_sum fun y _ => hpoint y
    _ = (2 : ℝ) ^ (N - n₀) * ((2 : ℝ) ^ (-(N : ℤ)) + (2 : ℝ) ^ (-(2 * N : ℤ))) := by
        rw [sum_const, hmatch_card, nsmul_eq_mul]; push_cast; rfl
    _ = (2 : ℝ) ^ (-(n₀ : ℤ)) + (2 : ℝ) ^ (-((N + n₀ : ℕ) : ℤ)) := by
        rw [mul_add, ← zpow_natCast (2 : ℝ) (N - n₀), ← zpow_add₀ (by norm_num),
          ← zpow_add₀ (by norm_num)]
        have h1 : ((N - n₀ : ℕ) : ℤ) + -(N : ℤ) = -(n₀ : ℤ) := by omega
        have h2 : ((N - n₀ : ℕ) : ℤ) + -(2 * N : ℤ) = -((N + n₀ : ℕ) : ℤ) := by omega
        rw [h1, h2]
    _ ≤ (2 : ℝ) ^ (-(n₀ : ℤ)) + (2 : ℝ) ^ (-(2 * n₀ : ℤ)) := by
        have hexp : (-((N + n₀ : ℕ) : ℤ)) ≤ -(2 * (n₀ : ℤ)) := by omega
        exact add_le_add le_rfl (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp)

/-- Unconditional entropy lower bound for `Z = gadget(x₂, ..., x_k)` under uniform inputs:
applying Lemma `extractor` to `S = Set.univ` yields `H(Z) ≥ n₀ - 1` whenever `n₀ ≥ 1`. -/
theorem entropy_gadget_ge {p n n₀ : ℕ} (hp : 1 ≤ p) (hN : 0 < n / 2 ^ (p + 1))
    (hp4 : p ^ 4 ≤ 2 ^ (n / 2 ^ (p + 1))) (hn₀ : n₀ ≤ n / 2 ^ (p + 1)) (hn₀_pos : 1 ≤ n₀) :
    (n₀ : ℝ) - 1 ≤
      shannonEntropy ((PMF.uniformOfFintype (Fin p → BitString n)).map (gadget p n n₀ hN hn₀)) := by
  classical
  set μ := (PMF.uniformOfFintype (Fin p → BitString n)).map (gadget p n n₀ hN hn₀)
  have hpoint (z : BitString n₀) : (μ z).toReal ≤ (2 : ℝ) ^ (-((n₀ : ℝ) - 1)) := by
    have huniv : IsCylinderIntersection ((Finset.univ : Finset (Fin p → BitString n)) :
        Set (Fin p → BitString n)) := by
      rw [Finset.coe_univ]
      exact NOF.isCylinderIntersection_iff.mpr
        ⟨fun _ _ => true, NOF.cylinderIntersection_true.symm⟩
    have hcard : 2 ^ (n * p - n / 2 ^ (p + 1)) ≤
        (Finset.univ : Finset (Fin p → BitString n)).card := by
      rw [Finset.card_univ]
      have htot : Fintype.card (Fin p → BitString n) = 2 ^ (n * p) := by
        simp [← pow_mul]
      rw [htot]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    have hex := gadget_extractor hp hN hp4 hn₀ Finset.univ huniv hcard z
    have hμz : (μ z).toReal =
        ((Finset.univ.filter fun x => gadget p n n₀ hN hn₀ x = z).card : ℝ) /
          ((Finset.univ : Finset (Fin p → BitString n)).card : ℝ) := by
      rw [PMF.map_apply, tsum_fintype]
      simp only [PMF.uniformOfFintype_apply, Finset.card_univ]
      rw [ENNReal.toReal_sum fun _ _ => by split_ifs <;> simp]
      simp only [apply_ite ENNReal.toReal, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_zero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      congr 1
      have hflt : (Finset.univ.filter fun x => z = gadget p n n₀ hN hn₀ x) =
          (Finset.univ.filter fun x => gadget p n n₀ hN hn₀ x = z) := by
        ext x; simp [eq_comm]
      rw [hflt]
    rw [hμz]
    refine hex.trans ?_
    have h2 : (2 : ℝ) ^ (-(2 * n₀ : ℤ)) ≤ (2 : ℝ) ^ (-(n₀ : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hdouble :
        (2 : ℝ) ^ (-(n₀ : ℤ)) + (2 : ℝ) ^ (-(n₀ : ℤ)) = (2 : ℝ) ^ (-((n₀ : ℝ) - 1)) := by
      have hz : (2 : ℝ) ^ (-(n₀ : ℤ)) = (2 : ℝ) ^ (-(n₀ : ℝ)) := by
        rw [← Real.rpow_intCast]; norm_cast
      rw [← two_mul, hz]
      calc (2 : ℝ) * (2 : ℝ) ^ (-(n₀ : ℝ))
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(n₀ : ℝ)) := by rw [Real.rpow_one]
        _ = (2 : ℝ) ^ ((1 : ℝ) + -(n₀ : ℝ)) := (Real.rpow_add (by norm_num) _ _).symm
        _ = (2 : ℝ) ^ (-((n₀ : ℝ) - 1)) := by congr 1; ring
    linarith
  change (n₀ : ℝ) - 1 ≤ PMF.entropy μ
  rw [PMF.entropy_eq_sum_surprisal]
  have hsurp (z : BitString n₀) (hz : (μ z).toReal ≠ 0) :
      (n₀ : ℝ) - 1 ≤ PMF.surprisal μ z := by
    rw [PMF.surprisal, le_neg, Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
      (lt_of_le_of_ne ENNReal.toReal_nonneg hz.symm)]
    exact hpoint z
  calc (n₀ : ℝ) - 1 = ∑ z : BitString n₀, (μ z).toReal * ((n₀ : ℝ) - 1) := by
        rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
    _ ≤ ∑ z : BitString n₀, (μ z).toReal * PMF.surprisal μ z := by
        refine sum_le_sum fun z _ => ?_
        by_cases hz : (μ z).toReal = 0
        · simp [hz]
        · exact mul_le_mul_of_nonneg_left (hsurp z hz) ENNReal.toReal_nonneg

end Gadget

/-! ### Compiling formalization-note witnesses for Step 1 and uniformity -/

/-- Witness for `QCCvsRCC.tex:26,36`: with `q = 2 ^ N` (`N = n / 2 ^ k ≥ 1`) and `k ≥ 2` total
players (`k - 1` gadget inputs), choosing `r = 2 ^ (k + 1)` blocks gives domain size
`2 ^ (2 * (2 ^ k * N) * (k - 1))` rather than `2 ^ ((2 ^ k * N) * (k - 1))`; choosing
`r = 2 ^ k = 2 ^ ((k - 1) + 1)` matches both `Lemma disperser` for `k - 1` players and the
input size `{0, 1}^{n (k - 1)}`. -/
theorem witness_block_count_mismatch (k N : ℕ) (hk : 2 ≤ k) (hN : 1 ≤ N) :
    2 ^ (k + 1) * N * (k - 1) ≠ 2 ^ k * N * (k - 1) := by
  have hpos : 0 < 2 ^ k * N * (k - 1) := by
    have hk1 : 0 < k - 1 := by omega
    exact Nat.mul_pos (Nat.mul_pos (by positivity) hN) hk1
  have h2 : 2 ^ (k + 1) * N * (k - 1) = 2 * (2 ^ k * N * (k - 1)) := by
    rw [pow_succ]; ring
  omega

/-- Witness for `QCCvsRCC.tex:150,197`: for `k = 3` (`2` gadget inputs), `r = 1`, `F = ZMod 2`,
`gipField` takes value `0` on `3` of the `4` inputs (`3/4 ≠ 1/2`), so `gipField` over `k - 1 ≥ 2`
inputs is biased toward `0` rather than literally uniform (and hence `H(Z) < n₀`, though
`n₀ - 1 ≤ H(Z) ≤ n₀` suffices for both Lemmas `info_upper_bound` and `entropy_loss`). -/
theorem witness_gip_nonuniform :
    ((Finset.univ.filter fun x : Fin 2 → Fin 1 → ZMod 2 => gipField x = 0).card : ℝ) /
      (Fintype.card (Fin 2 → Fin 1 → ZMod 2) : ℝ) = 3 / 4 ∧
    (3 / 4 : ℝ) ≠ 1 / 2 := by
  constructor
  · have h1 : (Finset.univ.filter fun x : Fin 2 → Fin 1 → ZMod 2 => gipField x = 0).card = 3 := by
      decide
    have h2 : Fintype.card (Fin 2 → Fin 1 → ZMod 2) = 4 := by decide
    rw [h1, h2]
    norm_num
  · norm_num

end Papers.arxiv_2603_22795

end
