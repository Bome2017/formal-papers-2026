module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Korbelář, Jiří Tolar, "Structure
   of Clifford groups of composite finite quantum systems", arXiv:2606.08215 (v1),
   https://arxiv.org/abs/2606.08215. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.GroupExtension.Basic
public import Papers.arxiv_2606_08215.CliffordKernels
public import TauCeti.GroupTheory.GroupExtension.Of.Surjective
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Symplectic Quotient Isomorphisms and Natural Exact Sequences

This module completes the formalization of Theorem 2.2 (`\label{theorem_1}`) of
`arXiv:2606.08215v1` and constructs the natural short exact sequences of Section 3:
* Surjectivity of $\overline{\pi} : \overline{\mathcal{C}}_d \to^* \mathrm{Sp}_d$ and
  $\pi : \mathcal{C}_d \to^* \mathrm{Sp}_d$ via an explicit Stone–von Neumann intertwiner;
* Quotient isomorphisms $\overline{\mathcal{C}}_d / \overline{\mathcal{H}}_d \simeq^*
  \mathrm{Sp}_d$ and $\mathcal{C}_d / \mathcal{H}_d \simeq^* \mathrm{Sp}_d$;
* Natural short exact sequences `cliffordExtension` and `projCliffordExtension`.

All results in this module are proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.08215».projCliffordToSp_surjective`,
  `Papers.«arxiv-2606.08215».cliffordToSp_surjective`: epimorphism claims of Theorem 2.2.
* `Papers.«arxiv-2606.08215».projCliffordQuotientEquiv`,
  `Papers.«arxiv-2606.08215».cliffordQuotientEquiv`: quotient isomorphisms onto $\mathrm{Sp}_d$.
* `Papers.«arxiv-2606.08215».projCliffordExtension`,
  `Papers.«arxiv-2606.08215».cliffordExtension`: canonical `GroupExtension` objects of Section 3.

## Source correspondence

* `arXiv:2606.08215v1`, Section 2 (lines 250–273): Theorem 2.2 (`\label{theorem_1}`) and
  quotient isomorphism $\mathcal{C}_d / \mathcal{H}_d \cong \overline{\mathcal{C}}_d /
  \overline{\mathcal{H}}_d \cong \mathrm{Sp}_d$.
* `arXiv:2606.08215v1`, Section 3 (lines 324–335): the two natural short exact sequences.
-/

public section

namespace Papers.arxiv_2606_08215

open scoped Matrix

/-! ### Surjectivity of $\overline{\pi}$ and $\pi$ via Stone–von Neumann intertwiner -/

private lemma exists_unitary_pow_eq_inv {n : ℕ} [NeZero n] (ζ : unitary ℂ) :
    ∃ z : unitary ℂ, z ^ n = ζ⁻¹ := by
  have hnorm : ‖ζ.1‖ = 1 := by
    have h1 : star ζ.1 * ζ.1 = 1 := Unitary.coe_star_mul_self ζ
    have hn : ‖ζ.1‖ * ‖ζ.1‖ = 1 := by
      have h := congrArg norm h1
      simp only [norm_mul, norm_star, norm_one] at h
      exact h
    nlinarith [norm_nonneg ζ.1]
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff ζ.1).mp hnorm
  have hmem : Complex.exp (((-θ / (n : ℝ) : ℝ) : ℂ) * Complex.I) ∈ unitary ℂ := by
    rw [Unitary.mem_iff_star_mul_self, RCLike.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  let z : unitary ℂ := ⟨Complex.exp (((-θ / (n : ℝ) : ℝ) : ℂ) * Complex.I), hmem⟩
  refine ⟨z, eq_inv_of_mul_eq_one_left (Subtype.ext ?_)⟩
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [Submonoid.coe_mul, SubmonoidClass.coe_pow, OneMemClass.coe_one, ← hθ,
    ← Complex.exp_nat_mul]
  push_cast
  have harg : (n : ℂ) * ((-(θ : ℂ) / (n : ℂ)) * Complex.I) + (θ : ℂ) * Complex.I = 0 := by
    rw [← mul_assoc, mul_div_cancel₀ _ hn0]
    ring
  rw [← Complex.exp_add, harg, Complex.exp_zero]

private lemma prod_zpow_fin {k : ℕ} (a : ℂ) (ha : a ≠ 0) (f : Fin k → ℤ) :
    (∏ r : Fin k, a ^ f r) = a ^ (∑ r : Fin k, f r) := by
  have h : ∀ s : Finset (Fin k), (∏ r ∈ s, a ^ f r) = a ^ (∑ r ∈ s, f r) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert r s hr ih => rw [Finset.prod_insert hr, Finset.sum_insert hr, zpow_add₀ ha, ih]
  exact h Finset.univ

private lemma comm_phase_eq_of_symp {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] {H : SMat d}
    (hH : (H.adjoint * SMat.J d * H).Congruent (SMat.J d)) (a₁ b₁ a₂ b₂ : Fin k → ℤ) :
    (∏ i, (omega (d i)) ^ ((H.actFst a₂ b₂ i) * (H.actSnd a₁ b₁ i) -
        (H.actFst a₁ b₁ i) * (H.actSnd a₂ b₂ i))) =
      ∏ i, (omega (d i)) ^ (a₂ i * b₁ i - a₁ i * b₂ i) := by
  set L : ℕ := Finset.univ.lcm d
  have hL_ne : L ≠ 0 := by
    rw [ne_eq, Finset.lcm_eq_zero_iff]
    rintro ⟨r, _, hr⟩
    exact NeZero.ne (d r) hr
  have hL_nz : NeZero L := ⟨hL_ne⟩
  have homega_div : ∀ r : Fin k, omega (d r) = (omega L) ^ (L / d r) := fun r ↦
    (omega_div_pow (Finset.dvd_lcm (Finset.mem_univ r)) hL_ne).symm
  let v₁ : Fin k × Fin 2 → ℤ := fun p ↦ if p.2 = 0 then a₁ p.1 else b₁ p.1
  let v₂ : Fin k × Fin 2 → ℤ := fun p ↦ if p.2 = 0 then a₂ p.1 else b₂ p.1
  have hLHS_bilin : (∑ r : Fin k, ((L / d r : ℕ) : ℤ) *
        (H.actFst a₁ b₁ r * H.actSnd a₂ b₂ r - H.actSnd a₁ b₁ r * H.actFst a₂ b₂ r)) =
      ∑ p : Fin k × Fin 2, ∑ q : Fin k × Fin 2,
        v₁ p * (((L / d p.1 : ℕ) : ℤ) * (H.adjoint * SMat.J d * H).toMatrix p q) * v₂ q := by
    have hact_v : ∀ r ρ, (∑ p : Fin k × Fin 2, H.toMatrix (r, ρ) p * v₁ p) =
        (if ρ = 0 then H.actFst a₁ b₁ r else H.actSnd a₁ b₁ r) := by
      intro r ρ
      rw [Fintype.sum_prod_type]
      fin_cases ρ <;>
        simp [v₁, Fin.sum_univ_two, SMat.actFst_apply, SMat.actSnd_apply]
    have hact_v₂ : ∀ r ρ, (∑ q : Fin k × Fin 2, H.toMatrix (r, ρ) q * v₂ q) =
        (if ρ = 0 then H.actFst a₂ b₂ r else H.actSnd a₂ b₂ r) := by
      intro r ρ
      rw [Fintype.sum_prod_type]
      fin_cases ρ <;>
        simp [v₂, Fin.sum_univ_two, SMat.actFst_apply, SMat.actSnd_apply]
    calc
      (∑ r : Fin k, ((L / d r : ℕ) : ℤ) *
          (H.actFst a₁ b₁ r * H.actSnd a₂ b₂ r - H.actSnd a₁ b₁ r * H.actFst a₂ b₂ r))
          = ∑ r : Fin k, ((L / d r : ℕ) : ℤ) *
              ((∑ p, H.toMatrix (r, 0) p * v₁ p) * (∑ q, H.toMatrix (r, 1) q * v₂ q) -
                (∑ p, H.toMatrix (r, 1) p * v₁ p) * (∑ q, H.toMatrix (r, 0) q * v₂ q)) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hact_v r 0, hact_v r 1, hact_v₂ r 0, hact_v₂ r 1]
        rfl
      _ = ∑ r : Fin k, ∑ p : Fin k × Fin 2, ∑ q : Fin k × Fin 2,
            v₁ p * (((L / d r : ℕ) : ℤ) *
              (H.toMatrix (r, 0) p * H.toMatrix (r, 1) q -
                H.toMatrix (r, 1) p * H.toMatrix (r, 0) q)) * v₂ q := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul, mul_sub, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ by ring
      _ = ∑ p : Fin k × Fin 2, ∑ q : Fin k × Fin 2,
            v₁ p * (∑ r : Fin k, ((L / d r : ℕ) : ℤ) *
              (H.toMatrix (r, 0) p * H.toMatrix (r, 1) q -
                H.toMatrix (r, 1) p * H.toMatrix (r, 0) q)) * v₂ q := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ p : Fin k × Fin 2, ∑ q : Fin k × Fin 2,
            v₁ p * (((L / d p.1 : ℕ) : ℤ) * (H.adjoint * SMat.J d * H).toMatrix p q) * v₂ q := by
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        rw [← smat_lcm_adjoint_J_mul_lcm_entry d H p.1 q.1 p.2 q.2]
  have hRHS_bilin : (∑ r : Fin k, ((L / d r : ℕ) : ℤ) * (a₁ r * b₂ r - b₁ r * a₂ r)) =
      ∑ p : Fin k × Fin 2, ∑ q : Fin k × Fin 2,
        v₁ p * (((L / d p.1 : ℕ) : ℤ) * (SMat.J d).toMatrix p q) * v₂ q := by
    rw [Fintype.sum_prod_type]
    symm
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fin.sum_univ_two]
    have hsum_col : ∀ ρ : Fin 2,
        (∑ q : Fin k × Fin 2,
          v₁ (r, ρ) * (((L / d r : ℕ) : ℤ) * (SMat.J d).toMatrix (r, ρ) q) * v₂ q) =
        ∑ σ : Fin 2,
          v₁ (r, ρ) * (((L / d r : ℕ) : ℤ) * J2 ρ σ) * v₂ (r, σ) := by
      intro ρ
      rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
      · simp [SMat.toMatrix_apply, SMat.J_blk, Nat.div_self (NeZero.pos (d r))]
      · intro l _ hl
        simp [SMat.toMatrix_apply, SMat.J_blk, Ne.symm hl]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hsum_col 0, hsum_col 1]
    simp [Fin.sum_univ_two, v₁, v₂]
    ring
  have hdvd_lcm := (SMat.congruent_iff_lcm _ _).mp hH
  have hdvd_diff : (L : ℤ) ∣
      (∑ r : Fin k, ((L / d r : ℕ) : ℤ) *
          (H.actFst a₂ b₂ r * H.actSnd a₁ b₁ r - H.actFst a₁ b₁ r * H.actSnd a₂ b₂ r)) -
        (∑ r : Fin k, ((L / d r : ℕ) : ℤ) * (a₂ r * b₁ r - a₁ r * b₂ r)) := by
    have hdiff_eq : (∑ r : Fin k, ((L / d r : ℕ) : ℤ) *
          (H.actFst a₂ b₂ r * H.actSnd a₁ b₁ r - H.actFst a₁ b₁ r * H.actSnd a₂ b₂ r)) -
        (∑ r : Fin k, ((L / d r : ℕ) : ℤ) * (a₂ r * b₁ r - a₁ r * b₂ r)) =
      -(∑ p : Fin k × Fin 2, ∑ q : Fin k × Fin 2,
          v₁ p * (((L / d p.1 : ℕ) : ℤ) *
            ((H.adjoint * SMat.J d * H).toMatrix p q - (SMat.J d).toMatrix p q)) * v₂ q) := by
      have hh1 : (∑ r : Fin k, ((L / d r : ℕ) : ℤ) *
            (H.actFst a₂ b₂ r * H.actSnd a₁ b₁ r - H.actFst a₁ b₁ r * H.actSnd a₂ b₂ r)) =
          -(∑ r : Fin k, ((L / d r : ℕ) : ℤ) *
            (H.actFst a₁ b₁ r * H.actSnd a₂ b₂ r - H.actSnd a₁ b₁ r * H.actFst a₂ b₂ r)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      have hh2 : (∑ r : Fin k, ((L / d r : ℕ) : ℤ) * (a₂ r * b₁ r - a₁ r * b₂ r)) =
          -(∑ r : Fin k, ((L / d r : ℕ) : ℤ) * (a₁ r * b₂ r - b₁ r * a₂ r)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hh1, hh2, hLHS_bilin, hRHS_bilin]
      simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hdiff_eq]
    refine dvd_neg.mpr (Finset.dvd_sum fun p _ ↦ Finset.dvd_sum fun q _ ↦ ?_)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hdvd_lcm p.1 q.1 p.2 q.2) _) _
  have homega1 := (@omega_zpow_eq_one_iff L hL_nz _).mpr hdvd_diff
  rw [zpow_sub₀ (omega_ne_zero L), div_eq_one_iff_eq (zpow_ne_zero _ (omega_ne_zero L))] at homega1
  simp_rw [homega_div, ← zpow_natCast, ← zpow_mul, prod_zpow_fin (omega L) (omega_ne_zero L)]
  exact homega1

private lemma zpow_left_comm_of_central' {G : Type*} [Group G] {A B c : G}
    (hc : ∀ g : G, c * g = g * c) (hAB : A * B = c * (B * A)) (a b : ℤ) :
    A ^ a * B ^ b = c ^ (a * b) * (B ^ b * A ^ a) := by
  have hc_inv : ∀ g : G, c⁻¹ * g = g * c⁻¹ := fun g ↦ by
    apply mul_left_cancel (a := c)
    rw [← mul_assoc, mul_inv_cancel, one_mul, ← mul_assoc, hc g, mul_assoc, mul_inv_cancel, mul_one]
  have hpow : ∀ (X Y d : G), (∀ g : G, d * g = g * d) → X * Y = d * (Y * X) →
      ∀ m : ℕ, X ^ m * Y = d ^ m * (Y * X ^ m) := by
    intro X Y d hd hXY m
    have hd_pow : ∀ k : ℕ, d ^ k * X = X * d ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_assoc, hd, ← mul_assoc, ih, mul_assoc]
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        X ^ (m + 1) * Y = X * (X ^ m * Y) := by rw [pow_succ', mul_assoc]
        _ = (X * d ^ m) * (Y * X ^ m) := by rw [ih, ← mul_assoc]
        _ = d ^ m * ((X * Y) * X ^ m) := by rw [← hd_pow m]; simp only [mul_assoc]
        _ = d ^ m * ((d * (Y * X)) * X ^ m) := by rw [hXY]
        _ = d ^ (m + 1) * (Y * X ^ (m + 1)) := by
          rw [pow_succ d, pow_succ' X m]; simp only [mul_assoc]
  have hzpow : ∀ (X Y d : G), (∀ g : G, d * g = g * d) → X * Y = d * (Y * X) →
      ∀ i : ℤ, X ^ i * Y = d ^ i * (Y * X ^ i) := by
    intro X Y d hd hXY i
    have hd_i : ∀ g : G, d⁻¹ * g = g * d⁻¹ := fun g ↦ by
      apply mul_left_cancel (a := d)
      rw [← mul_assoc, mul_inv_cancel, one_mul, ← mul_assoc, hd g, mul_assoc,
        mul_inv_cancel, mul_one]
    have hinv : X⁻¹ * Y = d⁻¹ * (Y * X⁻¹) := by
      apply mul_left_cancel (a := X)
      calc
        X * (X⁻¹ * Y) = Y := by simp
        _ = (d⁻¹ * d) * (Y * (X * X⁻¹)) := by simp
        _ = d⁻¹ * ((X * Y) * X⁻¹) := by rw [hXY]; simp only [mul_assoc]
        _ = (X * d⁻¹) * (Y * X⁻¹) := by rw [← hd_i X]; simp only [mul_assoc]
        _ = X * (d⁻¹ * (Y * X⁻¹)) := by simp only [mul_assoc]
    cases i with
    | ofNat m => simpa using hpow X Y d hd hXY m
    | negSucc m => simpa only [zpow_negSucc, inv_pow] using hpow X⁻¹ Y d⁻¹ hd_i hinv (m + 1)
  have h1 : A ^ a * B = c ^ a * (B * A ^ a) := hzpow A B c hc hAB a
  have hca : ∀ g : G, (c ^ (-a)) * g = g * (c ^ (-a)) := fun g ↦ by
    have hpow_g : ∀ k : ℕ, c ^ k * g = g * c ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_assoc, hc, ← mul_assoc, ih, mul_assoc]
    have hpow_gi : ∀ k : ℕ, (c⁻¹) ^ k * g = g * (c⁻¹) ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_assoc, hc_inv, ← mul_assoc, ih, mul_assoc]
    cases -a with
    | ofNat m => simpa using hpow_g m
    | negSucc m => simpa only [zpow_negSucc, inv_pow] using hpow_gi (m + 1)
  have hBA : B * A ^ a = (c ^ (-a)) * (A ^ a * B) := by
    rw [h1, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  have h2 := hzpow B (A ^ a) (c ^ (-a)) hca hBA b
  calc
    A ^ a * B ^ b = 1 * (A ^ a * B ^ b) := (one_mul _).symm
    _ = (c ^ (a * b) * (c ^ (-a)) ^ b) * (A ^ a * B ^ b) := by
      rw [← zpow_mul, neg_mul, mul_comm a b, ← zpow_add, add_neg_cancel, zpow_zero]
    _ = c ^ (a * b) * ((c ^ (-a)) ^ b * (A ^ a * B ^ b)) := by rw [mul_assoc]
    _ = c ^ (a * b) * (B ^ b * A ^ a) := by rw [← h2]

private lemma exists_single_intertwiner_ne_zero {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (A : MultiIdx d × MultiIdx d → Matrix.unitaryGroup (MultiIdx d) ℂ) :
    ∃ u v x y : MultiIdx d,
      (∑ p : MultiIdx d × MultiIdx d,
        (A p).1 x u * ((weylOp d (fun i ↦ ((p.1 i).val : ℤ))
          (fun i ↦ ((p.2 i).val : ℤ)))⁻¹).1 v y) ≠ 0 := by
  let idxA : MultiIdx d × MultiIdx d → Fin k → ℤ := fun p i ↦ ((p.1 i).val : ℤ)
  let idxB : MultiIdx d × MultiIdx d → Fin k → ℤ := fun p i ↦ ((p.2 i).val : ℤ)
  let B : MultiIdx d × MultiIdx d → Matrix (MultiIdx d) (MultiIdx d) ℂ :=
    fun p ↦ ((weylOp d (idxA p) (idxB p))⁻¹).1
  let N : ℕ := Fintype.card (MultiIdx d)
  have hsum_pos : (0 : ℝ) <
      ∑ u : MultiIdx d, ∑ v : MultiIdx d, ∑ x : MultiIdx d, ∑ y : MultiIdx d,
        Complex.normSq (∑ p : MultiIdx d × MultiIdx d, (A p).1 x u * B p v y) := by
    have hstep : ∀ u v x y : MultiIdx d,
        (Complex.normSq (∑ p : MultiIdx d × MultiIdx d, (A p).1 x u * B p v y) : ℂ) =
          ∑ p : MultiIdx d × MultiIdx d, ∑ q : MultiIdx d × MultiIdx d,
            (starRingEnd ℂ ((A p).1 x u) * (A q).1 x u) *
              (starRingEnd ℂ (B p v y) * B q v y) := by
      intro u v x y
      rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_mul]
      ring
    have hcomm : ∀ f : MultiIdx d → MultiIdx d → MultiIdx d → MultiIdx d →
          (MultiIdx d × MultiIdx d) → (MultiIdx d × MultiIdx d) → ℂ,
        (∑ u, ∑ v, ∑ x, ∑ y, ∑ p, ∑ q, f u v x y p q) =
          ∑ p, ∑ q, ∑ u, ∑ v, ∑ x, ∑ y, f u v x y p q := by
      intro f
      have h42 : ∀ (g : (MultiIdx d × MultiIdx d × MultiIdx d × MultiIdx d) →
            ((MultiIdx d × MultiIdx d) × (MultiIdx d × MultiIdx d)) → ℂ),
          (∑ z, ∑ w, g z w) = ∑ w, ∑ z, g z w := fun _ ↦ Finset.sum_comm
      have hL : (∑ u, ∑ v, ∑ x, ∑ y, ∑ p, ∑ q, f u v x y p q) =
          ∑ z : MultiIdx d × MultiIdx d × MultiIdx d × MultiIdx d,
            ∑ w : (MultiIdx d × MultiIdx d) × (MultiIdx d × MultiIdx d),
              f z.1 z.2.1 z.2.2.1 z.2.2.2 w.1 w.2 := by
        simp only [Fintype.sum_prod_type]
      have hR : (∑ p, ∑ q, ∑ u, ∑ v, ∑ x, ∑ y, f u v x y p q) =
          ∑ w : (MultiIdx d × MultiIdx d) × (MultiIdx d × MultiIdx d),
            ∑ z : MultiIdx d × MultiIdx d × MultiIdx d × MultiIdx d,
              f z.1 z.2.1 z.2.2.1 z.2.2.2 w.1 w.2 := by
        simp only [Fintype.sum_prod_type]
      rw [hL, h42, hR]
    have hterm : ∀ p q : MultiIdx d × MultiIdx d,
        (∑ u : MultiIdx d, ∑ v : MultiIdx d, ∑ x : MultiIdx d, ∑ y : MultiIdx d,
          (starRingEnd ℂ ((A p).1 x u) * (A q).1 x u) *
            (starRingEnd ℂ (B p v y) * B q v y)) =
        Matrix.trace ((A p).1ᴴ * (A q).1) *
          Matrix.trace ((weylOp d (idxA q) (idxB q)).1ᴴ *
            (weylOp d (idxA p) (idxB p)).1) := by
      intro p q
      have hWtr : (∑ u : MultiIdx d, ∑ x : MultiIdx d,
            starRingEnd ℂ ((A p).1 x u) * (A q).1 x u) =
          Matrix.trace ((A p).1ᴴ * (A q).1) := by
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      have hVtr : (∑ v : MultiIdx d, ∑ y : MultiIdx d,
            starRingEnd ℂ (B p v y) * B q v y) =
          Matrix.trace ((weylOp d (idxA q) (idxB q)).1ᴴ *
            (weylOp d (idxA p) (idxB p)).1) := by
        have h1 : (∑ v : MultiIdx d, ∑ y : MultiIdx d, starRingEnd ℂ (B p v y) * B q v y) =
            Matrix.trace ((B p)ᴴ * B q) := by
          rw [Finset.sum_comm]
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        have hinv_H : ∀ U : Matrix.unitaryGroup (MultiIdx d) ℂ, (U⁻¹).1 = U.1ᴴ := fun U ↦ by
          rw [← Matrix.star_eq_conjTranspose, ← Unitary.coe_star, Unitary.star_eq_inv]
        dsimp only [B] at h1 ⊢
        rw [hinv_H, hinv_H, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm] at h1
        exact h1
      have hfac : (∑ u : MultiIdx d, ∑ v : MultiIdx d, ∑ x : MultiIdx d, ∑ y : MultiIdx d,
            (starRingEnd ℂ ((A p).1 x u) * (A q).1 x u) *
              (starRingEnd ℂ (B p v y) * B q v y)) =
          (∑ u : MultiIdx d, ∑ x : MultiIdx d, starRingEnd ℂ ((A p).1 x u) * (A q).1 x u) *
            (∑ v : MultiIdx d, ∑ y : MultiIdx d, starRingEnd ℂ (B p v y) * B q v y) := by
        have h1 : ∀ u : MultiIdx d,
            (∑ v : MultiIdx d, ∑ x : MultiIdx d, ∑ y : MultiIdx d,
              (starRingEnd ℂ ((A p).1 x u) * (A q).1 x u) *
                (starRingEnd ℂ (B p v y) * B q v y)) =
            (∑ x : MultiIdx d, starRingEnd ℂ ((A p).1 x u) * (A q).1 x u) *
              (∑ v : MultiIdx d, ∑ y : MultiIdx d, starRingEnd ℂ (B p v y) * B q v y) := by
          intro u
          rw [Finset.sum_comm]
          have h2 : ∀ x : MultiIdx d,
              (∑ v : MultiIdx d, ∑ y : MultiIdx d,
                (starRingEnd ℂ ((A p).1 x u) * (A q).1 x u) *
                  (starRingEnd ℂ (B p v y) * B q v y)) =
              (starRingEnd ℂ ((A p).1 x u) * (A q).1 x u) *
                (∑ v : MultiIdx d, ∑ y : MultiIdx d, starRingEnd ℂ (B p v y) * B q v y) := by
            intro x
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
          simp_rw [h2]
          exact (Finset.sum_mul _ _ _).symm
        simp_rw [h1]
        exact (Finset.sum_mul _ _ _).symm
      rw [hfac, hWtr, hVtr]
    have hsumC : (∑ u : MultiIdx d, ∑ v : MultiIdx d, ∑ x : MultiIdx d, ∑ y : MultiIdx d,
          (Complex.normSq (∑ p : MultiIdx d × MultiIdx d, (A p).1 x u * B p v y) : ℂ)) =
        ((N : ℂ) ^ 2 * (N : ℂ) * (∏ i, (d i : ℂ))) := by
      simp_rw [hstep]
      rw [hcomm (fun u v x y p q ↦ (starRingEnd ℂ ((A p).1 x u) * (A q).1 x u) *
        (starRingEnd ℂ (B p v y) * B q v y))]
      calc
        (∑ p, ∑ q, ∑ u, ∑ v, ∑ x, ∑ y,
            (starRingEnd ℂ ((A p).1 x u) * (A q).1 x u) *
              (starRingEnd ℂ (B p v y) * B q v y))
            = ∑ p, ∑ q,
                Matrix.trace ((A p).1ᴴ * (A q).1) *
                  Matrix.trace ((weylOp d (idxA q) (idxB q)).1ᴴ *
                    (weylOp d (idxA p) (idxB p)).1) := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ hterm p q
        _ = ∑ p : MultiIdx d × MultiIdx d,
              Matrix.trace ((A p).1ᴴ * (A p).1) * (∏ i, (d i : ℂ)) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          have hqp : ∀ q : MultiIdx d × MultiIdx d,
              (∀ i, (idxA q i : ZMod (d i)) = idxA p i ∧ (idxB q i : ZMod (d i)) = idxB p i) ↔
                q = p := fun q ↦ by
            simp only [idxA, idxB]
            constructor
            · intro hq
              ext i
              · have := congrArg ZMod.val (hq i).1
                simpa [Nat.mod_eq_of_lt (q.1 i).isLt, Nat.mod_eq_of_lt (p.1 i).isLt] using this
              · have := congrArg ZMod.val (hq i).2
                simpa [Nat.mod_eq_of_lt (q.2 i).isLt, Nat.mod_eq_of_lt (p.2 i).isLt] using this
            · rintro rfl; intro i; simp
          rw [Finset.sum_eq_single p]
          · simp [trace_weylOp_ortho]
          · intro q _ hq
            have hnot : ¬ (∀ i, (idxA q i : ZMod (d i)) = idxA p i ∧
                (idxB q i : ZMod (d i)) = idxB p i) := fun hc ↦ hq ((hqp q).mp hc)
            simp [trace_weylOp_ortho, hnot]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        _ = ((N : ℂ) ^ 2 * (N : ℂ) * (∏ i, (d i : ℂ))) := by
          have h1 : ∀ p : MultiIdx d × MultiIdx d,
              Matrix.trace ((A p).1ᴴ * (A p).1) = (N : ℂ) := fun p ↦ by
            rw [← Matrix.star_eq_conjTranspose, Matrix.UnitaryGroup.star_mul_self,
              Matrix.trace_one, Fintype.card_pi]
            simp [N, Fintype.card_pi]
          have hcard : (Finset.univ : Finset (MultiIdx d × MultiIdx d)).card = N ^ 2 := by
            simp [N, Fintype.card_prod, sq]
          simp_rw [h1, Finset.sum_const, hcard, nsmul_eq_mul]
          push_cast
          ring
    have hre := congrArg Complex.re hsumC
    have hprod_eq : (∏ i, d i : ℕ) = N := by simp [N, Fintype.card_pi]
    have hprod_C : (∏ i, (d i : ℂ)) = (N : ℂ) := by
      rw [← Nat.cast_prod, hprod_eq]
    rw [hprod_C] at hre
    simp only [Complex.re_sum, Complex.ofReal_re] at hre
    have hre' : ((N : ℂ) ^ 2 * (N : ℂ) * (N : ℂ)).re = (N : ℝ) ^ 4 := by
      have hh : (N : ℂ) ^ 2 * (N : ℂ) * (N : ℂ) = (((N : ℝ) ^ 4 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hh, Complex.ofReal_re]
    rw [hre, hre']
    have hN_pos : 0 < N := Fintype.card_pos
    positivity
  by_contra hzero
  push Not at hzero
  have h0 : (∑ u : MultiIdx d, ∑ v : MultiIdx d, ∑ x : MultiIdx d, ∑ y : MultiIdx d,
      Complex.normSq (∑ p : MultiIdx d × MultiIdx d, (A p).1 x u * B p v y)) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦
      Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    dsimp only [B, idxA, idxB]
    rw [hzero u v x y, Complex.normSq_zero]
  linarith

private def finProd {G : Type*} [Monoid G] : {k : ℕ} → (Fin k → G) → G
  | 0, _ => 1
  | _ + 1, f => f 0 * finProd (fun i ↦ f i.succ)

private lemma finProd_congr {G : Type*} [Monoid G] {k : ℕ} {f g : Fin k → G}
    (h : ∀ i, f i = g i) : finProd f = finProd g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [finProd, h 0, ih fun i ↦ h i.succ]

private lemma finProd_one {G : Type*} [Monoid G] (k : ℕ) :
    finProd (fun _ : Fin k ↦ (1 : G)) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [finProd, one_mul, ih]

private lemma finProd_single {G : Type*} [Monoid G] {k : ℕ} (j : Fin k) {f : Fin k → G}
    (hf : ∀ i, i ≠ j → f i = 1) : finProd f = f j := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [finProd]
      have htail : (fun i : Fin k ↦ f i.succ) = fun _ ↦ 1 :=
        funext fun i ↦ hf i.succ (Fin.succ_ne_zero i)
      rw [htail, finProd_one, mul_one]
    | succ j₀ =>
      simp only [finProd, hf 0 (Fin.succ_ne_zero j₀).symm, one_mul]
      exact ih j₀ fun i hi ↦ hf i.succ fun h ↦ hi (Fin.succ_inj.mp h)

private lemma finProd_comm_left {G : Type*} [Monoid G] {k : ℕ} {a : G} {f : Fin k → G}
    (hf : ∀ i, Commute a (f i)) : Commute a (finProd f) := by
  induction k with
  | zero => exact Commute.one_right a
  | succ k ih => exact Commute.mul_right (hf 0) (ih fun i ↦ hf i.succ)

private lemma finProd_mul_of_comm {G : Type*} [Monoid G] {k : ℕ}
    (f g h : Fin k → G) (z : Fin k → G)
    (hfg : ∀ i j, i ≠ j → Commute (g i) (f j))
    (hstep : ∀ i, f i * g i = z i * h i)
    (hz : ∀ i (x : G), z i * x = x * z i) :
    finProd f * finProd g = finProd z * finProd h := by
  induction k with
  | zero => simp [finProd]
  | succ k ih =>
    have hcomm : Commute (g 0) (finProd fun i : Fin k ↦ f i.succ) :=
      finProd_comm_left fun i ↦ hfg 0 i.succ (Fin.succ_ne_zero i).symm
    have hrec := ih (fun i ↦ f i.succ) (fun i ↦ g i.succ) (fun i ↦ h i.succ) (fun i ↦ z i.succ)
      (fun i j hij ↦ hfg i.succ j.succ fun h ↦ hij (Fin.succ_inj.mp h))
      (fun i ↦ hstep i.succ) (fun i x ↦ hz i.succ x)
    have hzc : ∀ x : G, finProd (fun i : Fin k ↦ z i.succ) * x =
        x * finProd (fun i : Fin k ↦ z i.succ) := fun x ↦
      ((finProd_comm_left (a := x) fun i ↦ (hz i.succ x).symm).eq).symm
    calc
      (f 0 * finProd fun i ↦ f i.succ) * (g 0 * finProd fun i ↦ g i.succ)
          = f 0 * ((finProd fun i ↦ f i.succ) * g 0) * finProd fun i ↦ g i.succ := by
        simp only [mul_assoc]
      _ = f 0 * (g 0 * finProd fun i ↦ f i.succ) * finProd fun i ↦ g i.succ := by
        rw [← hcomm.eq]
      _ = (f 0 * g 0) * ((finProd fun i ↦ f i.succ) * (finProd fun i ↦ g i.succ)) := by
        simp only [mul_assoc]
      _ = (z 0 * h 0) * ((finProd fun i ↦ z i.succ) * (finProd fun i ↦ h i.succ)) := by
        rw [hstep 0, hrec]
      _ = z 0 * ((h 0 * finProd fun i ↦ z i.succ) * finProd fun i ↦ h i.succ) := by
        simp only [mul_assoc]
      _ = (z 0 * finProd fun i ↦ z i.succ) * (h 0 * finProd fun i ↦ h i.succ) := by
        rw [← hzc (h 0)]; simp only [mul_assoc]

private lemma finProd_scalarUnit {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ {k : ℕ} (c : Fin k → unitary ℂ),
      finProd (fun j ↦ scalarUnit α (c j)) =
        scalarUnit α ⟨∏ j, (c j).1, Submonoid.prod_mem _ fun j _ ↦ (c j).2⟩
  | 0, _ => by
    simp only [finProd, Finset.univ_eq_empty, Finset.prod_empty]
    rw [← scalarUnit_one]
    rfl
  | _ + 1, c => by
    rw [finProd, finProd_scalarUnit, scalarUnit_mul]
    congr 1
    exact Subtype.ext (by simp [Fin.prod_univ_succ])

/-- Surjectivity of $\overline{\pi} : \overline{\mathcal{C}}_d \to^* \mathrm{Sp}_d$
(Theorem 2.2 / `\label{theorem_1}`). -/
theorem projCliffordToSp_surjective {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    Function.Surjective (projCliffordToSp d) := by
  intro h
  rcases Sp.exists_rep h with ⟨H, hH_symp, rfl⟩
  let e : Fin k → Fin k → ℤ := fun j ↦ Pi.single j 1
  let P₀ : Fin k → Matrix.unitaryGroup (MultiIdx d) ℂ :=
    fun j ↦ weylOp d (H.actFst (e j) 0) (H.actSnd (e j) 0)
  let Q₀ : Fin k → Matrix.unitaryGroup (MultiIdx d) ℂ :=
    fun j ↦ weylOp d (H.actFst 0 (e j)) (H.actSnd 0 (e j))
  have hd_dvd_scale : ∀ i j : Fin k,
      (d i : ℤ) ∣ (d j : ℤ) * ((d i / Nat.gcd (d i) (d j) : ℕ) : ℤ) := by
    intro i j
    have hnat : d i ∣ d j * (d i / Nat.gcd (d i) (d j)) := by
      conv_lhs => rw [← Nat.div_mul_cancel (Nat.gcd_dvd_left (d i) (d j))]
      rw [mul_comm (d j)]
      exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right (d i) (d j))
    simpa only [Nat.cast_mul] using Int.natCast_dvd_natCast.mpr hnat
  have hP₀_pow : ∀ j : Fin k, (P₀ j) ^ (d j) =
      scalarUnit (MultiIdx d) (weylPowPhase d (H.actFst (e j) 0) (H.actSnd (e j) 0) (d j)) := by
    intro j
    dsimp [P₀]
    rw [weylOp_pow]
    have hw1 : weylOp d (fun i ↦ (d j : ℤ) * H.actFst (e j) 0 i)
        (fun i ↦ (d j : ℤ) * H.actSnd (e j) 0 i) = 1 := by
      rw [← weylOp_zero d]
      refine weylOp_congr d (fun i ↦ ?_) (fun i ↦ ?_)
      · rw [Pi.zero_apply, Int.cast_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [SMat.actFst_apply, Pi.zero_apply, mul_zero, add_zero, e, Pi.single_apply,
          mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, SMat.toMatrix_apply]
        rw [← mul_assoc]
        exact dvd_mul_of_dvd_left (hd_dvd_scale i j) _
      · rw [Pi.zero_apply, Int.cast_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [SMat.actSnd_apply, Pi.zero_apply, mul_zero, add_zero, e, Pi.single_apply,
          mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, SMat.toMatrix_apply]
        rw [← mul_assoc]
        exact dvd_mul_of_dvd_left (hd_dvd_scale i j) _
    rw [hw1, mul_one]
  have hQ₀_pow : ∀ j : Fin k, (Q₀ j) ^ (d j) =
      scalarUnit (MultiIdx d) (weylPowPhase d (H.actFst 0 (e j)) (H.actSnd 0 (e j)) (d j)) := by
    intro j
    dsimp [Q₀]
    rw [weylOp_pow]
    have hw1 : weylOp d (fun i ↦ (d j : ℤ) * H.actFst 0 (e j) i)
        (fun i ↦ (d j : ℤ) * H.actSnd 0 (e j) i) = 1 := by
      rw [← weylOp_zero d]
      refine weylOp_congr d (fun i ↦ ?_) (fun i ↦ ?_)
      · rw [Pi.zero_apply, Int.cast_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [SMat.actFst_apply, Pi.zero_apply, mul_zero, zero_add, e, Pi.single_apply,
          mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, SMat.toMatrix_apply]
        rw [← mul_assoc]
        exact dvd_mul_of_dvd_left (hd_dvd_scale i j) _
      · rw [Pi.zero_apply, Int.cast_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [SMat.actSnd_apply, Pi.zero_apply, mul_zero, zero_add, e, Pi.single_apply,
          mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, SMat.toMatrix_apply]
        rw [← mul_assoc]
        exact dvd_mul_of_dvd_left (hd_dvd_scale i j) _
    rw [hw1, mul_one]
  choose zP hzP using fun j ↦
    exists_unitary_pow_eq_inv (n := d j)
      (weylPowPhase d (H.actFst (e j) 0) (H.actSnd (e j) 0) (d j))
  choose zQ hzQ using fun j ↦
    exists_unitary_pow_eq_inv (n := d j)
      (weylPowPhase d (H.actFst 0 (e j)) (H.actSnd 0 (e j)) (d j))
  let P' : Fin k → Matrix.unitaryGroup (MultiIdx d) ℂ :=
    fun j ↦ scalarUnit (MultiIdx d) (zP j) * P₀ j
  let Q' : Fin k → Matrix.unitaryGroup (MultiIdx d) ℂ :=
    fun j ↦ scalarUnit (MultiIdx d) (zQ j) * Q₀ j
  have hP'_pow : ∀ j : Fin k, (P' j) ^ (d j) = 1 := fun j ↦ by
    simp only [P', scalarUnit_mul_pow, hzP j, hP₀_pow j, scalarUnit_mul, inv_mul_cancel,
      scalarUnit_one]
  have hQ'_pow : ∀ j : Fin k, (Q' j) ^ (d j) = 1 := fun j ↦ by
    simp only [Q', scalarUnit_mul_pow, hzQ j, hQ₀_pow j, scalarUnit_mul, inv_mul_cancel,
      scalarUnit_one]
  have hcomm_mat : ∀ a₁ b₁ a₂ b₂ : Fin k → ℤ,
      weylOp d (H.actFst a₁ b₁) (H.actSnd a₁ b₁) * weylOp d (H.actFst a₂ b₂) (H.actSnd a₂ b₂) =
        scalarUnit (MultiIdx d)
          ⟨∏ i, (omega (d i)) ^ (a₂ i * b₁ i - a₁ i * b₂ i),
            Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩ *
        (weylOp d (H.actFst a₂ b₂) (H.actSnd a₂ b₂) *
          weylOp d (H.actFst a₁ b₁) (H.actSnd a₁ b₁)) := by
    intro a₁ b₁ a₂ b₂
    rw [weylOp_comm]
    congr 2
    exact Subtype.ext (comm_phase_eq_of_symp d hH_symp a₁ b₁ a₂ b₂)
  have hmul_sc : ∀ (z₁ z₂ : unitary ℂ) (A B : Matrix.unitaryGroup (MultiIdx d) ℂ),
      (scalarUnit (MultiIdx d) z₁ * A) * (scalarUnit (MultiIdx d) z₂ * B) =
        scalarUnit (MultiIdx d) (z₁ * z₂) * (A * B) := fun z₁ z₂ A B ↦ by
    rw [mul_assoc (scalarUnit (MultiIdx d) z₁), ← mul_assoc A, ← scalarUnit_comm _ z₂ A,
      mul_assoc (scalarUnit (MultiIdx d) z₂), ← mul_assoc (scalarUnit (MultiIdx d) z₁),
      scalarUnit_mul]
  have hPP_comm : ∀ r s : Fin k, r ≠ s → Commute (P' r) (P' s) := by
    intro r s _
    dsimp only [Commute, SemiconjBy, P']
    rw [hmul_sc, hmul_sc, hcomm_mat (e r) 0 (e s) 0]
    have hph : (⟨∏ i, (omega (d i)) ^ (e s i * (0 : Fin k → ℤ) i - e r i * (0 : Fin k → ℤ) i),
        Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩ : unitary ℂ) = 1 :=
      Subtype.ext (by simp)
    rw [hph, scalarUnit_one, one_mul, mul_comm (zP r) (zP s)]
  have hQQ_comm : ∀ r s : Fin k, r ≠ s → Commute (Q' r) (Q' s) := by
    intro r s _
    dsimp only [Commute, SemiconjBy, Q']
    rw [hmul_sc, hmul_sc, hcomm_mat 0 (e r) 0 (e s)]
    have hph : (⟨∏ i, (omega (d i)) ^ ((0 : Fin k → ℤ) i * e r i - (0 : Fin k → ℤ) i * e s i),
        Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩ : unitary ℂ) = 1 :=
      Subtype.ext (by simp)
    rw [hph, scalarUnit_one, one_mul, mul_comm (zQ r) (zQ s)]
  have hQP_comm_ne : ∀ r s : Fin k, r ≠ s → Commute (Q' r) (P' s) := by
    intro r s hrs
    dsimp only [Commute, SemiconjBy, Q', P']
    rw [hmul_sc, hmul_sc, hcomm_mat 0 (e r) (e s) 0]
    have hph : (⟨∏ i, (omega (d i)) ^ (e s i * e r i - (0 : Fin k → ℤ) i * (0 : Fin k → ℤ) i),
        Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩ : unitary ℂ) = 1 := by
      apply Subtype.ext
      dsimp only
      rw [OneMemClass.coe_one]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      by_cases hir : i = r
      · subst hir; simp [e, hrs.symm]
      · simp [e, hir]
    rw [hph, scalarUnit_one, one_mul, mul_comm (zQ r) (zP s)]
  have hQP_same : ∀ j : Fin k, Q' j * P' j =
      scalarUnit (MultiIdx d) ⟨omega (d j), omega_mem_unitary (d j)⟩ * (P' j * Q' j) := by
    intro j
    dsimp only [Q', P']
    rw [hmul_sc, hmul_sc, hcomm_mat 0 (e j) (e j) 0]
    have hph : (⟨∏ i, (omega (d i)) ^ (e j i * e j i - (0 : Fin k → ℤ) i * (0 : Fin k → ℤ) i),
        Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩ : unitary ℂ) =
        ⟨omega (d j), omega_mem_unitary (d j)⟩ := by
      apply Subtype.ext
      dsimp only
      rw [Finset.prod_eq_single j]
      · simp [e]
      · intro i _ hij; simp [e, hij]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hph, mul_comm (zQ j) (zP j), ← mul_assoc, scalarUnit_mul,
      mul_comm (zP j * zQ j), ← scalarUnit_mul, mul_assoc]
  let W' : (Fin k → ℤ) → (Fin k → ℤ) → Matrix.unitaryGroup (MultiIdx d) ℂ :=
    fun a b ↦ finProd fun j : Fin k ↦ P' j ^ (a j) * Q' j ^ (b j)
  have hP'_congr : ∀ (j : Fin k) {u₁ u₂ : ℤ}, (u₁ : ZMod (d j)) = u₂ → P' j ^ u₁ = P' j ^ u₂ := by
    intro j u₁ u₂ hu
    rcases (ZMod.intCast_eq_intCast_iff_dvd_sub u₂ u₁ (d j)).mp hu.symm with ⟨r, hr⟩
    have h1 : u₁ = (d j : ℤ) * r + u₂ := sub_eq_iff_eq_add.mp hr
    rw [h1, zpow_add, zpow_mul, zpow_natCast, hP'_pow j, one_zpow, one_mul]
  have hQ'_congr : ∀ (j : Fin k) {v₁ v₂ : ℤ}, (v₁ : ZMod (d j)) = v₂ → Q' j ^ v₁ = Q' j ^ v₂ := by
    intro j v₁ v₂ hv
    rcases (ZMod.intCast_eq_intCast_iff_dvd_sub v₂ v₁ (d j)).mp hv.symm with ⟨r, hr⟩
    have h1 : v₁ = (d j : ℤ) * r + v₂ := sub_eq_iff_eq_add.mp hr
    rw [h1, zpow_add, zpow_mul, zpow_natCast, hQ'_pow j, one_zpow, one_mul]
  have hW'_congr : ∀ {a₁ b₁ a₂ b₂ : Fin k → ℤ},
      (∀ i, (a₁ i : ZMod (d i)) = a₂ i) → (∀ i, (b₁ i : ZMod (d i)) = b₂ i) →
      W' a₁ b₁ = W' a₂ b₂ := fun ha hb ↦
    finProd_congr fun j ↦ by rw [hP'_congr j (ha j), hQ'_congr j (hb j)]
  have hW'_zero : W' 0 0 = 1 := by
    dsimp only [W']
    have h1 : (fun j : Fin k ↦ P' j ^ ((0 : Fin k → ℤ) j) * Q' j ^ ((0 : Fin k → ℤ) j)) =
        fun _ ↦ 1 := funext fun j ↦ by simp
    rw [h1, finProd_one]
  have hW'_mul : ∀ a₁ b₁ a₂ b₂ : Fin k → ℤ,
      W' a₁ b₁ * W' a₂ b₂ =
        scalarUnit (MultiIdx d)
          ⟨∏ i, (omega (d i)) ^ (a₂ i * b₁ i),
            Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩ *
        W' (a₁ + a₂) (b₁ + b₂) := by
    intro a₁ b₁ a₂ b₂
    let z : Fin k → Matrix.unitaryGroup (MultiIdx d) ℂ := fun j ↦
      scalarUnit (MultiIdx d) ⟨(omega (d j)) ^ (a₂ j * b₁ j), omega_zpow_mem_unitary (d j) _⟩
    have hfg : ∀ i j : Fin k, i ≠ j →
        Commute (P' i ^ a₂ i * Q' i ^ b₂ i) (P' j ^ a₁ j * Q' j ^ b₁ j) := fun i j hij ↦ by
      refine Commute.mul_left ?_ ?_
      · exact Commute.mul_right ((hPP_comm i j hij).zpow_zpow _ _)
          ((hQP_comm_ne j i hij.symm).symm.zpow_zpow _ _)
      · exact Commute.mul_right ((hQP_comm_ne i j hij).zpow_zpow _ _)
          ((hQQ_comm i j hij).zpow_zpow _ _)
    have hstep : ∀ j : Fin k,
        (P' j ^ a₁ j * Q' j ^ b₁ j) * (P' j ^ a₂ j * Q' j ^ b₂ j) =
          z j * (P' j ^ ((a₁ + a₂) j) * Q' j ^ ((b₁ + b₂) j)) := by
      intro j
      have hc_ord := zpow_left_comm_of_central'
        (c := scalarUnit (MultiIdx d) ⟨omega (d j), omega_mem_unitary (d j)⟩)
        (fun g ↦ scalarUnit_comm _ _ g) (hQP_same j) (b₁ j) (a₂ j)
      calc
        (P' j ^ a₁ j * Q' j ^ b₁ j) * (P' j ^ a₂ j * Q' j ^ b₂ j)
            = P' j ^ a₁ j * (Q' j ^ b₁ j * P' j ^ a₂ j) * Q' j ^ b₂ j := by
          simp only [mul_assoc]
        _ = (P' j ^ a₁ j *
                scalarUnit (MultiIdx d) ⟨omega (d j), omega_mem_unitary (d j)⟩ ^ (b₁ j * a₂ j)) *
              (P' j ^ a₂ j * Q' j ^ b₁ j) * Q' j ^ b₂ j := by
          rw [hc_ord]; simp only [mul_assoc]
        _ = z j * (P' j ^ ((a₁ + a₂) j) * Q' j ^ ((b₁ + b₂) j)) := by
          rw [scalarUnit_zpow, ← scalarUnit_comm _ _ (P' j ^ a₁ j)]
          simp only [Pi.add_apply, zpow_add, mul_assoc]
          congr 2
          exact Subtype.ext (by simp [Unitary.coe_zpow, mul_comm (b₁ j) (a₂ j)])
    have hz : ∀ j (x : Matrix.unitaryGroup (MultiIdx d) ℂ), z j * x = x * z j :=
      fun j x ↦ scalarUnit_comm _ _ x
    dsimp only [W']
    rw [finProd_mul_of_comm _ _ _ z hfg hstep hz]
    congr 1
    exact finProd_scalarUnit fun j ↦
      ⟨(omega (d j)) ^ (a₂ j * b₁ j), omega_zpow_mem_unitary (d j) _⟩
  have hW'_act : ∀ a b : Fin k → ℤ, ∃ ζ : unitary ℂ,
      W' a b = scalarUnit (MultiIdx d) ζ * weylOp d (H.actFst a b) (H.actSnd a b) := by
    let Good : (Fin k → ℤ) → (Fin k → ℤ) → Prop := fun a b ↦
      ∃ ζ : unitary ℂ, W' a b = scalarUnit (MultiIdx d) ζ * weylOp d (H.actFst a b) (H.actSnd a b)
    have hG0 : Good 0 0 := ⟨1, by simp [hW'_zero]⟩
    have hG_add : ∀ {a₁ b₁ a₂ b₂}, Good a₁ b₁ → Good a₂ b₂ → Good (a₁ + a₂) (b₁ + b₂) := by
      rintro a₁ b₁ a₂ b₂ ⟨ζ₁, hz₁⟩ ⟨ζ₂, hz₂⟩
      let w₁ : unitary ℂ :=
        ⟨∏ i, (omega (d i)) ^ (a₂ i * b₁ i),
          Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩
      let w₂ : unitary ℂ :=
        ⟨∏ i, (omega (d i)) ^ (H.actFst a₂ b₂ i * H.actSnd a₁ b₁ i),
          Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩
      have hw : W' (a₁ + a₂) (b₁ + b₂) = scalarUnit (MultiIdx d) w₁⁻¹ * (W' a₁ b₁ * W' a₂ b₂) := by
        rw [hW'_mul a₁ b₁ a₂ b₂, ← mul_assoc, scalarUnit_mul, inv_mul_cancel, scalarUnit_one,
          one_mul]
      refine ⟨w₁⁻¹ * ζ₁ * ζ₂ * w₂, ?_⟩
      rw [hw, hz₁, hz₂]
      calc
        scalarUnit (MultiIdx d) w₁⁻¹ *
            ((scalarUnit (MultiIdx d) ζ₁ * weylOp d (H.actFst a₁ b₁) (H.actSnd a₁ b₁)) *
             (scalarUnit (MultiIdx d) ζ₂ * weylOp d (H.actFst a₂ b₂) (H.actSnd a₂ b₂)))
            = scalarUnit (MultiIdx d) w₁⁻¹ *
                (scalarUnit (MultiIdx d) (ζ₁ * ζ₂) *
                  (weylOp d (H.actFst a₁ b₁) (H.actSnd a₁ b₁) *
                   weylOp d (H.actFst a₂ b₂) (H.actSnd a₂ b₂))) := by
          rw [← mul_assoc (scalarUnit (MultiIdx d) ζ₁ * _),
            mul_assoc (scalarUnit (MultiIdx d) ζ₁), ← scalarUnit_comm (MultiIdx d) ζ₂,
            ← mul_assoc (scalarUnit (MultiIdx d) ζ₁), scalarUnit_mul, mul_assoc]
        _ = scalarUnit (MultiIdx d) (w₁⁻¹ * ζ₁ * ζ₂ * w₂) *
              weylOp d (H.actFst (a₁ + a₂) (b₁ + b₂)) (H.actSnd (a₁ + a₂) (b₁ + b₂)) := by
          rw [weylOp_mul, ← mul_assoc (scalarUnit (MultiIdx d) (ζ₁ * ζ₂)), scalarUnit_mul,
            ← mul_assoc (scalarUnit (MultiIdx d) w₁⁻¹), scalarUnit_mul,
            SMat.actFst_add, SMat.actSnd_add]
          dsimp only [w₂]
          simp only [mul_assoc]
    have hG_neg : ∀ {a b}, Good a b → Good (-a) (-b) := by
      rintro a b ⟨ζ, hz⟩
      let w₁ : unitary ℂ :=
        ⟨∏ i, (omega (d i)) ^ ((-a i) * b i),
          Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩
      let w₂ : unitary ℂ :=
        ⟨∏ i, (omega (d i)) ^ (H.actFst a b i * H.actSnd a b i),
          Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩
      have hw : W' (-a) (-b) = scalarUnit (MultiIdx d) w₁ * (W' a b)⁻¹ := by
        have hmul : W' a b * W' (-a) (-b) = scalarUnit (MultiIdx d) w₁ := by
          have h := hW'_mul a b (-a) (-b)
          rw [add_neg_cancel, add_neg_cancel, hW'_zero, mul_one] at h
          exact h
        apply mul_left_cancel (a := W' a b)
        rw [hmul, ← mul_assoc (W' a b), ← scalarUnit_comm _ w₁ (W' a b), mul_assoc,
          mul_inv_cancel, mul_one]
      refine ⟨w₁ * ζ⁻¹ * w₂, ?_⟩
      rw [hw, hz, mul_inv_rev, scalarUnit_inv, weylOp_inv,
        ← scalarUnit_comm (MultiIdx d) ζ⁻¹ (scalarUnit _ w₂ * _), ← mul_assoc, scalarUnit_mul,
        ← mul_assoc, scalarUnit_mul, SMat.actFst_neg, SMat.actSnd_neg]
    have hG_zsmul : ∀ (m : ℤ) {a b}, Good a b → Good (fun i ↦ m * a i) (fun i ↦ m * b i) := by
      intro m a b hab
      have hnat : ∀ n : ℕ, Good (fun i ↦ (n : ℤ) * a i) (fun i ↦ (n : ℤ) * b i) := by
        intro n
        induction n with
        | zero => simp only [Nat.cast_zero, zero_mul]; exact hG0
        | succ n ih =>
          have ha : (fun i ↦ ((n + 1 : ℕ) : ℤ) * a i) = (fun i ↦ (n : ℤ) * a i) + a := by
            ext i; simp only [Pi.add_apply]; push_cast; ring
          have hb : (fun i ↦ ((n + 1 : ℕ) : ℤ) * b i) = (fun i ↦ (n : ℤ) * b i) + b := by
            ext i; simp only [Pi.add_apply]; push_cast; ring
          rw [ha, hb]
          exact hG_add ih hab
      rcases Int.natAbs_eq m with hm | hm
      · rw [hm]; exact hnat m.natAbs
      · have ha : (fun i ↦ m * a i) = -(fun i ↦ (m.natAbs : ℤ) * a i) := by
          ext i; rw [hm]; simp [neg_mul]
        have hb : (fun i ↦ m * b i) = -(fun i ↦ (m.natAbs : ℤ) * b i) := by
          ext i; rw [hm]; simp [neg_mul]
        rw [ha, hb]
        exact hG_neg (hnat m.natAbs)
    have hGP : ∀ j : Fin k, Good (e j) 0 := fun j ↦ ⟨zP j, by
      dsimp only [W']
      rw [finProd_single j]
      · simp [e, P', P₀]
      · intro i hij; simp [e, hij]⟩
    have hGQ : ∀ j : Fin k, Good 0 (e j) := fun j ↦ ⟨zQ j, by
      dsimp only [W']
      rw [finProd_single j]
      · simp [e, Q', Q₀]
      · intro i hij; simp [e, hij]⟩
    intro a b
    have hsum : ∀ s : Finset (Fin k),
        Good (fun i ↦ ∑ j ∈ s, a j * e j i) (fun i ↦ ∑ j ∈ s, b j * e j i) := by
      intro s
      induction s using Finset.induction with
      | empty => simp only [Finset.sum_empty]; exact hG0
      | insert j s hj ih =>
        have ha : (fun i ↦ ∑ r ∈ insert j s, a r * e r i) =
            (fun i ↦ a j * e j i) + (fun i ↦ ∑ r ∈ s, a r * e r i) := by
          ext i; simp [Finset.sum_insert hj]
        have hb : (fun i ↦ ∑ r ∈ insert j s, b r * e r i) =
            (fun i ↦ b j * e j i) + (fun i ↦ ∑ r ∈ s, b r * e r i) := by
          ext i; simp [Finset.sum_insert hj]
        rw [ha, hb]
        have hz0a : (fun i ↦ a j * (0 : Fin k → ℤ) i) = 0 := by ext i; simp
        have hz0b : (fun i ↦ b j * (0 : Fin k → ℤ) i) = 0 := by ext i; simp
        have hPj : Good (fun i ↦ a j * e j i) 0 := by
          have h1 := hG_zsmul (a j) (hGP j)
          rwa [hz0a] at h1
        have hQj : Good 0 (fun i ↦ b j * e j i) := by
          have h1 := hG_zsmul (b j) (hGQ j)
          rwa [hz0b] at h1
        have hPQj := hG_add hPj hQj
        simp only [add_zero, zero_add] at hPQj
        exact hG_add hPQj ih
    have ha_univ : (fun i ↦ ∑ j : Fin k, a j * e j i) = a := by
      ext i; simp [e, Pi.single_apply, Finset.sum_ite_eq]
    have hb_univ : (fun i ↦ ∑ j : Fin k, b j * e j i) = b := by
      ext i; simp [e, Pi.single_apply, Finset.sum_ite_eq]
    have hu := hsum Finset.univ
    rwa [ha_univ, hb_univ] at hu
  let idxA : MultiIdx d × MultiIdx d → Fin k → ℤ := fun p i ↦ ((p.1 i).val : ℤ)
  let idxB : MultiIdx d × MultiIdx d → Fin k → ℤ := fun p i ↦ ((p.2 i).val : ℤ)
  let M_op : Matrix (MultiIdx d) (MultiIdx d) ℂ → Matrix (MultiIdx d) (MultiIdx d) ℂ :=
    fun E ↦ ∑ p : MultiIdx d × MultiIdx d,
      (W' (idxA p) (idxB p)).1 * E * ((weylOp d (idxA p) (idxB p))⁻¹).1
  have hM_inter : ∀ (E : Matrix (MultiIdx d) (MultiIdx d) ℂ) (a b : Fin k → ℤ),
      (W' a b).1 * M_op E = M_op E * (weylOp d a b).1 := by
    intro E a b
    let q : MultiIdx d × MultiIdx d :=
      (fun i ↦ ⟨(a i).natMod (d i), Int.natMod_lt (NeZero.ne (d i))⟩,
       fun i ↦ ⟨(b i).natMod (d i), Int.natMod_lt (NeZero.ne (d i))⟩)
    have hqa : ∀ i, ((idxA q i : ℤ) : ZMod (d i)) = a i := fun i ↦ by
      have h0 : 0 ≤ a i % (d i : ℤ) :=
        Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (NeZero.ne (d i)))
      simp only [idxA, q, Int.natMod, Int.toNat_of_nonneg h0]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub (a i % (d i : ℤ)) (a i) (d i)).mpr
        ⟨a i / (d i : ℤ), by linarith [Int.mul_ediv_add_emod (a i) (d i : ℤ)]⟩
    have hqb : ∀ i, ((idxB q i : ℤ) : ZMod (d i)) = b i := fun i ↦ by
      have h0 : 0 ≤ b i % (d i : ℤ) :=
        Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (NeZero.ne (d i)))
      simp only [idxB, q, Int.natMod, Int.toNat_of_nonneg h0]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub (b i % (d i : ℤ)) (b i) (d i)).mpr
        ⟨b i / (d i : ℤ), by linarith [Int.mul_ediv_add_emod (b i) (d i : ℤ)]⟩
    rw [hW'_congr (fun i ↦ (hqa i).symm) (fun i ↦ (hqb i).symm),
      weylOp_congr d (fun i ↦ (hqa i).symm) (fun i ↦ (hqb i).symm)]
    dsimp [M_op]
    rw [Finset.mul_sum, Finset.sum_mul]
    have hstep : ∀ p : MultiIdx d × MultiIdx d,
        (W' (idxA q) (idxB q)).1 *
            ((W' (idxA p) (idxB p)).1 * E * ((weylOp d (idxA p) (idxB p))⁻¹).1) =
          (W' (idxA (q + p)) (idxB (q + p))).1 * E *
            ((weylOp d (idxA (q + p)) (idxB (q + p)))⁻¹).1 *
            (weylOp d (idxA q) (idxB q)).1 := by
      intro p
      have haddA : ∀ i, ((idxA (q + p) i : ℤ) : ZMod (d i)) = ((idxA q + idxA p) i : ZMod (d i)) :=
        fun i ↦ by
          simp only [idxA, Prod.fst_add, Pi.add_apply, Fin.val_add, Int.cast_natCast,
            ZMod.natCast_mod, Nat.cast_add, Int.cast_add]
      have haddB : ∀ i, ((idxB (q + p) i : ℤ) : ZMod (d i)) = ((idxB q + idxB p) i : ZMod (d i)) :=
        fun i ↦ by
          simp only [idxB, Prod.snd_add, Pi.add_apply, Fin.val_add, Int.cast_natCast,
            ZMod.natCast_mod, Nat.cast_add, Int.cast_add]
      let w : unitary ℂ :=
        ⟨∏ i, (omega (d i)) ^ (idxA p i * idxB q i),
          Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩
      have hW_qp : W' (idxA q) (idxB q) * W' (idxA p) (idxB p) =
          scalarUnit (MultiIdx d) w * W' (idxA (q + p)) (idxB (q + p)) := by
        rw [hW'_mul, hW'_congr (fun i ↦ (haddA i).symm) (fun i ↦ (haddB i).symm)]
      have hV_qp : weylOp d (idxA q) (idxB q) * weylOp d (idxA p) (idxB p) =
          scalarUnit (MultiIdx d) w * weylOp d (idxA (q + p)) (idxB (q + p)) := by
        rw [weylOp_mul, weylOp_congr d (fun i ↦ (haddA i).symm) (fun i ↦ (haddB i).symm)]
      have hV_inv : (weylOp d (idxA p) (idxB p))⁻¹ =
          scalarUnit (MultiIdx d) w⁻¹ *
            ((weylOp d (idxA (q + p)) (idxB (q + p)))⁻¹ * weylOp d (idxA q) (idxB q)) := by
        apply mul_left_cancel (a := weylOp d (idxA q) (idxB q) * weylOp d (idxA p) (idxB p))
        rw [mul_assoc (weylOp d (idxA q) (idxB q)), mul_inv_cancel, mul_one, hV_qp,
          mul_assoc, ← mul_assoc (weylOp d (idxA (q + p)) (idxB (q + p))),
          ← scalarUnit_comm _ w⁻¹ _, mul_assoc (scalarUnit _ w⁻¹),
          ← mul_assoc (scalarUnit _ w), scalarUnit_mul, mul_inv_cancel, scalarUnit_one, one_mul,
          ← mul_assoc (weylOp d (idxA (q + p)) (idxB (q + p))), mul_inv_cancel, one_mul]
      calc
        (W' (idxA q) (idxB q)).1 *
            ((W' (idxA p) (idxB p)).1 * E * ((weylOp d (idxA p) (idxB p))⁻¹).1)
            = ((W' (idxA q) (idxB q) * W' (idxA p) (idxB p)).1) * E *
                ((weylOp d (idxA p) (idxB p))⁻¹).1 := by
          simp only [Submonoid.coe_mul, mul_assoc]
        _ = (w.1 • (W' (idxA (q + p)) (idxB (q + p))).1) * E *
              (w⁻¹.1 • ((weylOp d (idxA (q + p)) (idxB (q + p)))⁻¹).1 *
                (weylOp d (idxA q) (idxB q)).1) := by
          rw [hW_qp, hV_inv]
          simp [Submonoid.coe_mul, scalarUnit_val]
        _ = (W' (idxA (q + p)) (idxB (q + p))).1 * E *
              ((weylOp d (idxA (q + p)) (idxB (q + p)))⁻¹).1 *
              (weylOp d (idxA q) (idxB q)).1 := by
          rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
            ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, one_smul]
          simp only [mul_assoc]
    calc
      ∑ p : MultiIdx d × MultiIdx d,
          (W' (idxA q) (idxB q)).1 *
            ((W' (idxA p) (idxB p)).1 * E * ((weylOp d (idxA p) (idxB p))⁻¹).1)
          = ∑ p : MultiIdx d × MultiIdx d,
              (W' (idxA (q + p)) (idxB (q + p))).1 * E *
                ((weylOp d (idxA (q + p)) (idxB (q + p)))⁻¹).1 *
                (weylOp d (idxA q) (idxB q)).1 :=
        Finset.sum_congr rfl fun p _ ↦ hstep p
      _ = ∑ p : MultiIdx d × MultiIdx d,
            (W' (idxA p) (idxB p)).1 * E * ((weylOp d (idxA p) (idxB p))⁻¹).1 *
              (weylOp d (idxA q) (idxB q)).1 :=
        Fintype.sum_equiv (Equiv.addLeft q) _ _ fun p ↦ rfl
  have hex_entry : ∃ (u v x y : MultiIdx d), M_op (Matrix.single u v 1) x y ≠ 0 := by
    have hSingle : ∀ (u v x y : MultiIdx d),
        M_op (Matrix.single u v 1) x y =
          ∑ p : MultiIdx d × MultiIdx d,
            (W' (idxA p) (idxB p)).1 x u * ((weylOp d (idxA p) (idxB p))⁻¹).1 v y := by
      intro u v x y
      simp only [M_op, Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single v]
      · simp only [and_true]
        rw [Finset.sum_eq_single u]
        · simp
        · intro a _ ha
          simp [ha.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro b _ hb
        have hzero : (∑ a : MultiIdx d,
            (W' (idxA p) (idxB p)).1 x a * (if u = a ∧ v = b then (1 : ℂ) else 0)) = 0 := by
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          simp [hb.symm]
        rw [hzero, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    obtain ⟨u, v, x, y, hne⟩ := exists_single_intertwiner_ne_zero d (fun p ↦ W' (idxA p) (idxB p))
    exact ⟨u, v, x, y, by simpa only [hSingle u v x y] using hne⟩
  rcases hex_entry with ⟨u₀, v₀, x₀, y₀, hne0⟩
  let M₀ : Matrix (MultiIdx d) (MultiIdx d) ℂ := M_op (Matrix.single u₀ v₀ 1)
  have hM₀_comm : ∀ a b : Fin k → ℤ,
      (M₀ᴴ * M₀) * (weylOp d a b).1 = (weylOp d a b).1 * (M₀ᴴ * M₀) := by
    intro a b
    have h1 : (W' a b).1 * M₀ = M₀ * (weylOp d a b).1 := hM_inter _ a b
    have h2 : M₀ᴴ * (W' a b).1ᴴ = (weylOp d a b).1ᴴ * M₀ᴴ := by
      calc
        M₀ᴴ * (W' a b).1ᴴ = ((W' a b).1 * M₀)ᴴ := (Matrix.conjTranspose_mul _ _).symm
        _ = (M₀ * (weylOp d a b).1)ᴴ := by rw [h1]
        _ = (weylOp d a b).1ᴴ * M₀ᴴ := Matrix.conjTranspose_mul _ _
    have hW'_unit : (W' a b).1ᴴ * (W' a b).1 = 1 := by
      rw [← Matrix.star_eq_conjTranspose, Matrix.UnitaryGroup.star_mul_self]
    have hV_mul : (weylOp d a b).1 * (weylOp d a b).1ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      simp
    have h3 : (weylOp d a b).1 * M₀ᴴ = M₀ᴴ * (W' a b).1 := by
      calc
        (weylOp d a b).1 * M₀ᴴ
            = (weylOp d a b).1 * (M₀ᴴ * ((W' a b).1ᴴ * (W' a b).1)) := by rw [hW'_unit, mul_one]
        _ = (weylOp d a b).1 * ((M₀ᴴ * (W' a b).1ᴴ) * (W' a b).1) := by simp only [mul_assoc]
        _ = ((weylOp d a b).1 * (weylOp d a b).1ᴴ) * (M₀ᴴ * (W' a b).1) := by
          rw [h2]; simp only [mul_assoc]
        _ = M₀ᴴ * (W' a b).1 := by rw [hV_mul, one_mul]
    calc
      (M₀ᴴ * M₀) * (weylOp d a b).1 = M₀ᴴ * ((W' a b).1 * M₀) := by rw [mul_assoc, ← h1]
      _ = (M₀ᴴ * (W' a b).1) * M₀ := by simp only [mul_assoc]
      _ = ((weylOp d a b).1 * M₀ᴴ) * M₀ := by rw [← h3]
      _ = (weylOp d a b).1 * (M₀ᴴ * M₀) := by simp only [mul_assoc]
  obtain ⟨r, hr⟩ := eq_smul_one_of_comm_weylOp d (M₀ᴴ * M₀) hM₀_comm
  let S : ℝ := ∑ x : MultiIdx d, Complex.normSq (M₀ x y₀)
  have hr_eq : r = (S : ℂ) := by
    have hy0 := congr_fun (congr_fun hr y₀) y₀
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, smul_eq_mul, mul_one, RCLike.star_def] at hy0
    dsimp only [S]
    simp only [Complex.normSq_eq_conj_mul_self, Complex.ofReal_sum]
    exact hy0.symm
  have hS_pos : 0 < S := by
    have hx_le : Complex.normSq (M₀ x₀ y₀) ≤ S :=
      Finset.single_le_sum (f := fun x ↦ Complex.normSq (M₀ x y₀))
        (fun x _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ x₀)
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hne0) hx_le
  let s : ℝ := Real.sqrt S
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hS_pos
  have hs_sq : s * s = S := Real.mul_self_sqrt hS_pos.le
  let Umat : Matrix (MultiIdx d) (MultiIdx d) ℂ := ((s⁻¹ : ℝ) : ℂ) • M₀
  have hU_mem : Umat ∈ Matrix.unitaryGroup (MultiIdx d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul]
    simp only [Umat, RCLike.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm,
      smul_smul, hr, hr_eq]
    have hcoeff : ((s⁻¹ : ℝ) : ℂ) * (((s⁻¹ : ℝ) : ℂ) * (S : ℂ)) = 1 := by
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← hs_sq]
      have hreal : s⁻¹ * s⁻¹ * (s * s) = 1 := by
        rw [mul_assoc, ← mul_assoc s⁻¹ s s, inv_mul_cancel₀ hs_pos.ne', one_mul,
          inv_mul_cancel₀ hs_pos.ne']
      rw [hreal, Complex.ofReal_one]
    rw [hcoeff, one_smul]
  let U : Matrix.unitaryGroup (MultiIdx d) ℂ := ⟨Umat, hU_mem⟩
  have hU_conj : ∀ a b : Fin k → ℤ, U * weylOp d a b * U⁻¹ = W' a b := by
    intro a b
    apply Subtype.ext
    have h1 : (W' a b).1 * U.1 = U.1 * (weylOp d a b).1 := by
      simp only [U, Umat, mul_smul_comm, smul_mul_assoc]
      exact congrArg (((s⁻¹ : ℝ) : ℂ) • ·) (hM_inter (Matrix.single u₀ v₀ 1) a b)
    have hU_mul : U.1 * (U⁻¹).1 = 1 := by
      rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
    calc
      (U * weylOp d a b * U⁻¹).1 = (U.1 * (weylOp d a b).1) * (U⁻¹).1 := by
        simp only [Submonoid.coe_mul]
      _ = ((W' a b).1 * U.1) * (U⁻¹).1 := by rw [← h1]
      _ = (W' a b).1 := by rw [mul_assoc, hU_mul, mul_one]
  rcases Sp.exists_rep (Sp.mkOfSMat H hH_symp)⁻¹ with ⟨H', hH'_symp, hH'_eq⟩
  have hHH'_congr : (H * H').Congruent 1 :=
    (Sp.mkOfSMat_eq_iff (H * H') 1 (SMat.mul_symp hH_symp hH'_symp) (SMat.one_symp d)).mp
      (by
        rw [← Sp.mkOfSMat_mul H H' hH_symp hH'_symp, ← hH'_eq, mul_inv_cancel,
          Sp.mkOfSMat_one])
  have hU_cliff : U ∈ cliffordGroup d := by
    rw [mem_cliffordGroup_iff]
    intro g
    constructor
    · intro hg
      rcases (mem_heisenbergGroup_iff d g).mp hg with ⟨z, a, b, rfl⟩
      obtain ⟨ζ, hζ⟩ := hW'_act a b
      have hconj_g : U * (scalarUnit (MultiIdx d) z * weylOp d a b) * U⁻¹ =
          scalarUnit (MultiIdx d) (z * ζ) * weylOp d (H.actFst a b) (H.actSnd a b) := by
        calc
          U * (scalarUnit (MultiIdx d) z * weylOp d a b) * U⁻¹
              = (U * scalarUnit (MultiIdx d) z) * weylOp d a b * U⁻¹ := by
            simp only [mul_assoc]
          _ = (scalarUnit (MultiIdx d) z * U) * weylOp d a b * U⁻¹ := by
            rw [← scalarUnit_comm _ z U]
          _ = scalarUnit (MultiIdx d) z * (U * weylOp d a b * U⁻¹) := by
            simp only [mul_assoc]
          _ = scalarUnit (MultiIdx d) (z * ζ) * weylOp d (H.actFst a b) (H.actSnd a b) := by
            rw [hU_conj, hζ, ← mul_assoc, scalarUnit_mul]
      rw [hconj_g]
      exact (mem_heisenbergGroup_iff d _).mpr ⟨z * ζ, H.actFst a b, H.actSnd a b, rfl⟩
    · intro hg
      rcases (mem_heisenbergGroup_iff d _).mp hg with ⟨z, a, b, hzg⟩
      have hconj_back : U⁻¹ * weylOp d a b * U ∈ heisenbergGroup d := by
        let a' : Fin k → ℤ := H'.actFst a b
        let b' : Fin k → ℤ := H'.actSnd a b
        obtain ⟨ζ, hζ⟩ := hW'_act a' b'
        have ha_eq : ∀ i, ((H.actFst a' b') i : ZMod (d i)) = a i := fun i ↦ by
          rw [← SMat.actFst_mul]
          simpa [SMat.actFst_one] using SMat.actFst_congruent hHH'_congr (fun _ ↦ ⟨rfl, rfl⟩) i
        have hb_eq : ∀ i, ((H.actSnd a' b') i : ZMod (d i)) = b i := fun i ↦ by
          rw [← SMat.actSnd_mul]
          simpa [SMat.actSnd_one] using SMat.actSnd_congruent hHH'_congr (fun _ ↦ ⟨rfl, rfl⟩) i
        have hw_eq : U * weylOp d a' b' * U⁻¹ = scalarUnit (MultiIdx d) ζ * weylOp d a b := by
          rw [hU_conj, hζ, weylOp_congr d ha_eq hb_eq]
        have hback : U⁻¹ * weylOp d a b * U = scalarUnit (MultiIdx d) ζ⁻¹ * weylOp d a' b' := by
          apply mul_left_cancel (a := U)
          apply mul_right_cancel (b := U⁻¹)
          calc
            U * (U⁻¹ * weylOp d a b * U) * U⁻¹ = weylOp d a b := by
              simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
            _ = scalarUnit (MultiIdx d) ζ⁻¹ * (U * weylOp d a' b' * U⁻¹) := by
              rw [hw_eq, ← mul_assoc, scalarUnit_mul, inv_mul_cancel, scalarUnit_one, one_mul]
            _ = U * (scalarUnit (MultiIdx d) ζ⁻¹ * weylOp d a' b') * U⁻¹ := by
              rw [← mul_assoc U (scalarUnit (MultiIdx d) ζ⁻¹), ← scalarUnit_comm _ ζ⁻¹ U]
              simp only [mul_assoc]
        rw [hback]
        exact (mem_heisenbergGroup_iff d _).mpr ⟨ζ⁻¹, a', b', rfl⟩
      have hg_eq : g = scalarUnit (MultiIdx d) z * (U⁻¹ * weylOp d a b * U) := by
        apply mul_left_cancel (a := U)
        apply mul_right_cancel (b := U⁻¹)
        calc
          U * g * U⁻¹ = scalarUnit (MultiIdx d) z * weylOp d a b := hzg
          _ = U * (scalarUnit (MultiIdx d) z * (U⁻¹ * weylOp d a b * U)) * U⁻¹ := by
            rw [← mul_assoc U (scalarUnit (MultiIdx d) z), ← scalarUnit_comm _ z U]
            simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
      rw [hg_eq]
      exact (heisenbergGroup d).mul_mem (scalarUnit_mem_heisenbergGroup d z) hconj_back
  refine ⟨⟨adUnit U, (mem_projCliffordGroup_iff d _).mpr ⟨U, hU_cliff, rfl⟩⟩, ?_⟩
  rw [projCliffordToSp_eq_iff]
  refine isSympAction_of_rep d (Sp.mkOfSMat_val H hH_symp).symm fun a b ↦ ?_
  obtain ⟨ζ, hζ⟩ := hW'_act a b
  refine ⟨ζ, ?_⟩
  simpa [adUnit_apply, Submonoid.coe_mul, ← hζ] using congrArg Subtype.val (hU_conj a b)

/-- Surjectivity of $\pi : \mathcal{C}_d \to^* \mathrm{Sp}_d$ (Theorem 2.2). -/
theorem cliffordToSp_surjective {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    Function.Surjective (cliffordToSp d) := by
  intro h
  obtain ⟨φ, hφ⟩ := projCliffordToSp_surjective d h
  obtain ⟨U, rfl⟩ := cliffordToProjClifford_surjective d φ
  exact ⟨U, by simpa [cliffordToSp_apply] using hφ⟩

/-! ### Quotient isomorphisms and natural exact sequences -/

/-- Equivalence between the projective Heisenberg group and $\ker(\overline{\pi})$. -/
noncomputable def projHeisenbergMulEquivKer {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    projHeisenbergGroup d ≃* (projCliffordToSp d).ker where
  toFun φ := ⟨⟨φ.1, projHeisenberg_le_projClifford d φ.2⟩,
    (mem_ker_projCliffordToSp_iff d _).mpr φ.2⟩
  invFun ψ := ⟨ψ.1.1, (mem_ker_projCliffordToSp_iff d ψ.1).mp ψ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Equivalence between the Heisenberg group and $\ker(\pi)$. -/
noncomputable def heisenbergMulEquivKer {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    heisenbergGroup d ≃* (cliffordToSp d).ker where
  toFun U := ⟨⟨U.1, heisenbergGroup_le_cliffordGroup d U.2⟩,
    (mem_ker_cliffordToSp_iff d _).mpr U.2⟩
  invFun V := ⟨V.1.1, (mem_ker_cliffordToSp_iff d V.1).mp V.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Natural short exact sequence $1 \to \overline{\mathcal{H}}_d \to \overline{\mathcal{C}}_d \to
\mathrm{Sp}_d \to 1$ of Section 3. -/
noncomputable def projCliffordExtension {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    GroupExtension (projHeisenbergGroup d) (projCliffordGroup d) (Sp d) :=
  GroupExtension.ofMulEquivKer (projCliffordToSp_surjective d) (projHeisenbergMulEquivKer d)

/-- Natural short exact sequence $1 \to \mathcal{H}_d \to \mathcal{C}_d \to \mathrm{Sp}_d \to 1$
of Section 3. -/
noncomputable def cliffordExtension {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    GroupExtension (heisenbergGroup d) (cliffordGroup d) (Sp d) :=
  GroupExtension.ofMulEquivKer (cliffordToSp_surjective d) (heisenbergMulEquivKer d)

/-- Inclusion of `projCliffordExtension d` is subtype inclusion
$\overline{\mathcal{H}}_d \hookrightarrow \overline{\mathcal{C}}_d$. -/
@[simp]
theorem projCliffordExtension_inl_apply {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (φ : projHeisenbergGroup d) :
    ((projCliffordExtension d).inl φ : MulAut (Matrix (MultiIdx d) (MultiIdx d) ℂ)) = φ.1 := by
  rw [projCliffordExtension, GroupExtension.ofMulEquivKer_inl]
  rfl

/-- Projection of `projCliffordExtension d` is $\overline{\pi}$. -/
@[simp]
theorem projCliffordExtension_rightHom {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    (projCliffordExtension d).rightHom = projCliffordToSp d :=
  GroupExtension.ofMulEquivKer_rightHom (projCliffordToSp_surjective d) _

/-- Inclusion of `cliffordExtension d` is subtype inclusion
$\mathcal{H}_d \hookrightarrow \mathcal{C}_d$. -/
@[simp]
theorem cliffordExtension_inl_apply {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (U : heisenbergGroup d) :
    ((cliffordExtension d).inl U : Matrix.unitaryGroup (MultiIdx d) ℂ) = U.1 := by
  rw [cliffordExtension, GroupExtension.ofMulEquivKer_inl]
  rfl

/-- Projection of `cliffordExtension d` is $\pi$. -/
@[simp]
theorem cliffordExtension_rightHom {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    (cliffordExtension d).rightHom = cliffordToSp d :=
  GroupExtension.ofMulEquivKer_rightHom (cliffordToSp_surjective d) _

/-- Normality of $\overline{\mathcal{H}}_d$ inside $\overline{\mathcal{C}}_d$. -/
scoped instance instNormalProjHeisenbergSubgroupOf {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    ((projHeisenbergGroup d).subgroupOf (projCliffordGroup d)).Normal := by
  have heq : (projHeisenbergGroup d).subgroupOf (projCliffordGroup d) =
      (projCliffordToSp d).ker := by
    ext φ
    exact (mem_ker_projCliffordToSp_iff d φ).symm
  rw [heq]
  exact MonoidHom.normal_ker (projCliffordToSp d)

/-- Normality of $\mathcal{H}_d$ inside $\mathcal{C}_d$. -/
scoped instance instNormalHeisenbergSubgroupOf {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    ((heisenbergGroup d).subgroupOf (cliffordGroup d)).Normal := by
  have heq : (heisenbergGroup d).subgroupOf (cliffordGroup d) = (cliffordToSp d).ker := by
    ext U
    exact (mem_ker_cliffordToSp_iff d U).symm
  rw [heq]
  exact MonoidHom.normal_ker (cliffordToSp d)

/-- Quotient isomorphism $\overline{\mathcal{C}}_d / \overline{\mathcal{H}}_d \simeq^*
\mathrm{Sp}_d$ (Theorem 2.2 / `\label{theorem_1}`). -/
noncomputable def projCliffordQuotientEquiv {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    projCliffordGroup d ⧸ (projHeisenbergGroup d).subgroupOf (projCliffordGroup d) ≃*
      Sp d :=
  (QuotientGroup.quotientMulEquivOfEq (by
    ext φ
    exact (mem_ker_projCliffordToSp_iff d φ).symm)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (projCliffordToSp d)
      (projCliffordToSp_surjective d))

/-- Quotient isomorphism $\mathcal{C}_d / \mathcal{H}_d \simeq^* \mathrm{Sp}_d$ (Theorem 2.2 /
Section 2 lines 250–273). -/
noncomputable def cliffordQuotientEquiv {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    cliffordGroup d ⧸ (heisenbergGroup d).subgroupOf (cliffordGroup d) ≃* Sp d :=
  (QuotientGroup.quotientMulEquivOfEq (by
    ext U
    exact (mem_ker_cliffordToSp_iff d U).symm)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (cliffordToSp d)
      (cliffordToSp_surjective d))

/-- Canonical quotient isomorphism $\mathcal{C}_d / \mathcal{H}_d \simeq^*
\overline{\mathcal{C}}_d / \overline{\mathcal{H}}_d$ induced by $U \mapsto \mathrm{Ad}_U$
(Section 2 line 250). -/
noncomputable def cliffordQuotientEquivProjQuotient {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    cliffordGroup d ⧸ (heisenbergGroup d).subgroupOf (cliffordGroup d) ≃*
      projCliffordGroup d ⧸ (projHeisenbergGroup d).subgroupOf (projCliffordGroup d) :=
  (cliffordQuotientEquiv d).trans (projCliffordQuotientEquiv d).symm

end Papers.arxiv_2606_08215
