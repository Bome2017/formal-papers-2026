module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, Kewen Wu,
   "$\mathsf{QAC}^0$ Contains $\mathsf{TC}^0$ (with Many Copies of the Input)",
   arXiv:2601.03243, https://arxiv.org/abs/2601.03243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.TC0
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Muroga's Integer-Weight Theorem for Linear Threshold Functions

This module proves Muroga's (1971) theorem bounding the integer weights and threshold of any
Boolean linear threshold function on `k` variables by `(k + 1)! < 2 ^ ((k + 1) ^ 2)` via linear
programming vertex extraction and Cramer's rule.

## Main results

* `Papers.arxiv_2601_03243.factorial_succ_lt_two_pow_sq`: elementary bound
  `(k + 1)! < 2 ^ ((k + 1) ^ 2)`.
* `Papers.arxiv_2601_03243.muroga_small_weights`: every Boolean linear threshold function on `k`
  variables admits nonnegative integer weights and threshold at most `(k + 1)!`.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.BitString Finset Matrix

/-- The determinant of an `m × m` integer matrix with entries in `{-1, 0, 1}` has absolute value
at most `m!`. -/
private theorem det_abs_le_factorial {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : ∀ i j, |M i j| ≤ 1) : |M.det| ≤ (m.factorial : ℤ) := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin m, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin m), |(Equiv.Perm.sign σ : ℤ) * ∏ i : Fin m, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), (1 : ℤ) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [abs_mul, Finset.abs_prod]
        have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul]
        have hprod_le : ∀ (s : Finset (Fin m)), ∏ i ∈ s, |M (σ i) i| ≤ 1 := by
          intro s
          induction s using Finset.induction with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha]
            have h1 : |M (σ a) a| ≤ 1 := hM (σ a) a
            have h2 : 0 ≤ ∏ i ∈ s, |M (σ i) i| := Finset.prod_nonneg fun i _ => abs_nonneg _
            nlinarith
        exact hprod_le Finset.univ
    _ = (m.factorial : ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          mul_one]

/-- A square matrix over `ℝ` with linearly independent rows has nonzero determinant. -/
private theorem det_ne_zero_of_linearIndependent_rows {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hli : LinearIndependent ℝ A.row) : A.det ≠ 0 := by
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range A.row) := by
    have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range A.row)) = m := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have htop : Submodule.span ℝ (Set.range A.row) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hfin, Module.finrank_pi, Fintype.card_fin])
    exact htop.ge
  let b : Module.Basis (Fin m) ℝ (Fin m → ℝ) := Module.Basis.mk hli hspan
  let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => b.repr (Pi.single i 1) j
  have hb_apply : ∀ x, b x = A.row x := fun x => Module.Basis.mk_apply hli hspan x
  have hBA : B * A = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hrepr := congrFun (b.sum_repr (Pi.single i (1 : ℝ))) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb_apply, Matrix.row_apply] at hrepr
    simpa [B, Pi.single_apply, eq_comm] using hrepr
  intro hdet
  have h1 : (B * A).det = 1 := by rw [hBA, Matrix.det_one]
  rw [Matrix.det_mul, hdet, mul_zero] at h1
  exact zero_ne_one h1

/-- Elementary upper bound `(k + 1)! < 2 ^ ((k + 1) ^ 2)` for all `k : ℕ`. -/
theorem factorial_succ_lt_two_pow_sq (k : ℕ) : (k + 1).factorial < 2 ^ ((k + 1) ^ 2) := by
  have h1 : (k + 1).factorial ≤ (k + 1) ^ (k + 1) := Nat.factorial_le_pow (k + 1)
  have h2 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  have h3 : (k + 1) ^ (k + 1) < (2 ^ (k + 1)) ^ (k + 1) :=
    Nat.pow_lt_pow_left h2 (Nat.succ_ne_zero k)
  rw [← pow_mul, ← sq] at h3
  exact lt_of_le_of_lt h1 h3

/-- **Muroga's Integer-Weight Theorem** (1971): every linear threshold function on `k` Boolean
variables with arbitrary natural weights `w` and threshold `T` is realized by nonnegative integer
weights `w'` and threshold `T'` all bounded by `(k + 1)!`. -/
theorem muroga_small_weights {k : ℕ} (w : Fin k → ℕ) (T : ℕ) :
    ∃ (w' : Fin k → ℕ) (T' : ℕ),
      (∀ i, w' i ≤ (k + 1).factorial) ∧ T' ≤ (k + 1).factorial ∧
      ∀ x : BitString k,
        decide (T' ≤ ∑ i : Fin k, w' i * (x i).toNat) =
          decide (T ≤ ∑ i : Fin k, w i * (x i).toNat) := by
  let f : BitString k → Bool := fun x => decide (T ≤ ∑ i : Fin k, w i * (x i).toNat)
  by_cases hT0 : T = 0
  · refine ⟨fun _ => 0, 0, fun _ => Nat.zero_le _, Nat.zero_le _, fun x => ?_⟩
    simp [hT0]
  by_cases hAllFalse : ∀ x : BitString k, f x = false
  · refine ⟨fun _ => 0, 1, fun _ => Nat.zero_le _, Nat.factorial_pos (k + 1), fun x => ?_⟩
    change decide (1 ≤ ∑ i : Fin k, 0 * (x i).toNat) = f x
    rw [hAllFalse x]; simp
  -- Non-trivial case: `T ≥ 1` and there is some `x` with `f x = true`.
  let Idx := Fin (k + 1) ⊕ BitString k
  let rowZ (idx : Idx) : Fin (k + 1) → ℤ :=
    match idx with
    | Sum.inl r => fun j => if j = r then 1 else 0
    | Sum.inr x =>
        Fin.lastCases (if f x then -1 else 1)
          (fun i => if f x then ((x i).toNat : ℤ) else -((x i).toNat : ℤ))
  let rhsZ (idx : Idx) : ℤ :=
    match idx with
    | Sum.inl _ => 0
    | Sum.inr _ => 1
  have hrowZ_bd : ∀ idx j, |rowZ idx j| ≤ 1 := fun idx j => by
    cases idx with
    | inl r => dsimp only [rowZ]; split_ifs <;> decide
    | inr x =>
      dsimp only [rowZ]
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.lastCases_last]; cases f x <;> decide
      · simp only [Fin.lastCases_castSucc]; cases f x <;> cases x i <;> decide
  have hrhsZ_bd : ∀ idx, |rhsZ idx| ≤ 1 := fun idx => by
    dsimp only [rhsZ]; cases idx <;> norm_num
  let rowR (idx : Idx) : Fin (k + 1) → ℝ := fun j => (rowZ idx j : ℝ)
  let rhsR (idx : Idx) : ℝ := (rhsZ idx : ℝ)
  let Feasible (v : Fin (k + 1) → ℝ) : Prop := ∀ idx : Idx, rhsR idx ≤ dotProduct (rowR idx) v
  -- Initial feasible point `u = (2 * w_0, ..., 2 * w_{k-1}, 2 * T - 1)`.
  let u : Fin (k + 1) → ℝ :=
    Fin.lastCases (2 * (T : ℝ) - 1) (fun i => 2 * (w i : ℝ))
  have hu_feas : Feasible u := by
    intro idx
    cases idx with
    | inl r =>
      have hdot : dotProduct (rowR (Sum.inl r)) u = u r := by
        rw [dotProduct, Finset.sum_eq_single r]
        · simp [rowR, rowZ]
        · intro j _ hne; simp [rowR, rowZ, hne]
        · intro h; exact absurd (Finset.mem_univ r) h
      rw [hdot]; dsimp only [rhsR, rhsZ]; push_cast
      refine Fin.lastCases ?_ (fun i => ?_) r
      · simp only [u, Fin.lastCases_last]
        have : (1 : ℝ) ≤ T := by exact_mod_cast (Nat.pos_of_ne_zero hT0)
        linarith
      · simp only [u, Fin.lastCases_castSucc]; positivity
    | inr x =>
      dsimp only [rhsR, rhsZ, rowR, rowZ]
      rw [dotProduct, Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last, u, Int.cast_one]
      by_cases hfx : f x = true
      · simp only [hfx, ↓reduceIte, Int.cast_neg, Int.cast_one, Int.cast_natCast, neg_one_mul]
        have hsum : (T : ℝ) ≤ ∑ i : Fin k, (w i : ℝ) * ((x i).toNat : ℝ) := by
          have hnat : T ≤ ∑ i : Fin k, w i * (x i).toNat := by
            simpa [f] using hfx
          exact_mod_cast hnat
        have hrew : ∑ i : Fin k, ((x i).toNat : ℝ) * (2 * (w i : ℝ)) =
            2 * ∑ i : Fin k, (w i : ℝ) * ((x i).toNat : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hrew]; linarith
      · have hfx' : f x = false := Bool.eq_false_iff.mpr hfx
        simp only [hfx', Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_natCast,
          Int.cast_one, one_mul]
        have hlt : ∑ i : Fin k, w i * (x i).toNat + 1 ≤ T := by
          have hnot : ¬(T ≤ ∑ i : Fin k, w i * (x i).toNat) := by
            simpa [f] using hfx'
          omega
        have hsum : (∑ i : Fin k, (w i : ℝ) * ((x i).toNat : ℝ)) + 1 ≤ (T : ℝ) := by
          exact_mod_cast hlt
        have hrew : ∑ i : Fin k, -((x i).toNat : ℝ) * (2 * (w i : ℝ)) =
            -(2 * ∑ i : Fin k, (w i : ℝ) * ((x i).toNat : ℝ)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hrew]; linarith
  -- Tight-constraint span for any feasible point `v`.
  let tightSpan (v : Fin (k + 1) → ℝ) : Submodule ℝ (Fin (k + 1) → ℝ) :=
    Submodule.span ℝ {a | ∃ idx : Idx, dotProduct (rowR idx) v = rhsR idx ∧ rowR idx = a}
  -- Induction on the codimension `(k + 1) - finrank (tightSpan v)` to reach a vertex.
  have hvertex : ∀ (gap : ℕ) (v : Fin (k + 1) → ℝ), Feasible v →
      (k + 1) - Module.finrank ℝ (tightSpan v) ≤ gap →
      ∃ v' : Fin (k + 1) → ℝ, Feasible v' ∧ Module.finrank ℝ (tightSpan v') = k + 1 := by
    intro gap
    induction gap with
    | zero =>
      intro v hv hgap
      have hle : Module.finrank ℝ (tightSpan v) ≤ k + 1 := by
        simpa [Module.finrank_pi] using Submodule.finrank_le (tightSpan v)
      exact ⟨v, hv, by omega⟩
    | succ gap ih =>
      intro v hv hgap
      by_cases hfull : Module.finrank ℝ (tightSpan v) = k + 1
      · exact ⟨v, hv, hfull⟩
      have hlt : Module.finrank ℝ (tightSpan v) < k + 1 := by
        have hle : Module.finrank ℝ (tightSpan v) ≤ k + 1 := by
          simpa [Module.finrank_pi] using Submodule.finrank_le (tightSpan v)
        omega
      let r := Module.finrank ℝ (tightSpan v)
      let b := Module.finBasis ℝ (tightSpan v)
      let L : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
        { toFun := fun d j => dotProduct (b j).1 d
          map_add' := fun d₁ d₂ => funext fun j => dotProduct_add _ _ _
          map_smul' := fun c d => funext fun j => by
            simp only [dotProduct_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
      have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
        have hdim := LinearMap.finrank_range_add_finrank_ker L
        have hdom : Module.finrank ℝ (Fin (k + 1) → ℝ) = k + 1 := by simp
        have hrg : Module.finrank ℝ (LinearMap.range L) ≤ r := by
          simpa [Module.finrank_pi] using Submodule.finrank_le (LinearMap.range L)
        omega
      have hker_ne : LinearMap.ker L ≠ ⊥ := fun hbot => by
        rw [hbot, finrank_bot] at hker_pos; omega
      obtain ⟨d₀, hd₀_ker, hd₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hd₀_orth : ∀ a ∈ tightSpan v, dotProduct a d₀ = 0 := by
        intro a ha
        have hmem : (⟨a, ha⟩ : tightSpan v) = ∑ j : Fin r, b.repr ⟨a, ha⟩ j • b j :=
          (b.sum_repr ⟨a, ha⟩).symm
        have ha_eq : a = ∑ j : Fin r, b.repr ⟨a, ha⟩ j • (b j).1 := by
          simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hmem
        rw [ha_eq, sum_dotProduct]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [smul_dotProduct]
        have hj : L d₀ j = 0 := by
          have := LinearMap.mem_ker.mp hd₀_ker
          exact congrFun this j
        change b.repr ⟨a, ha⟩ j • (L d₀ j) = 0
        rw [hj, smul_zero]
      have hcoord_ne : ∃ j : Fin (k + 1), d₀ j ≠ 0 := by
        by_contra h; push Not at h; exact hd₀_ne (funext h)
      obtain ⟨j₀, hj₀⟩ := hcoord_ne
      let d : Fin (k + 1) → ℝ := if d₀ j₀ < 0 then d₀ else -d₀
      have hd_neg : d j₀ < 0 := by
        dsimp only [d]
        split_ifs with h
        · exact h
        · have : 0 < d₀ j₀ := lt_of_le_of_ne (le_of_not_gt h) hj₀.symm
          simp [this]
      have hd_orth : ∀ a ∈ tightSpan v, dotProduct a d = 0 := by
        intro a ha
        dsimp only [d]
        split_ifs
        · exact hd₀_orth a ha
        · rw [dotProduct_neg, hd₀_orth a ha, neg_zero]
      let decSet : Finset Idx := Finset.univ.filter fun idx => dotProduct (rowR idx) d < 0
      have hdec_ne : decSet.Nonempty := by
        refine ⟨Sum.inl j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hdot : dotProduct (rowR (Sum.inl j₀)) d = d j₀ := by
          rw [dotProduct, Finset.sum_eq_single j₀]
          · simp [rowR, rowZ]
          · intro j _ hne; simp [rowR, rowZ, hne]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        rwa [hdot]
      let stepLen (idx : Idx) : ℝ :=
        (dotProduct (rowR idx) v - rhsR idx) / (-(dotProduct (rowR idx) d))
      obtain ⟨idxStar, hidxStar_mem, hidxStar_min⟩ := Finset.exists_min_image decSet stepLen hdec_ne
      let tStar : ℝ := stepLen idxStar
      have hneg_star : dotProduct (rowR idxStar) d < 0 := (Finset.mem_filter.mp hidxStar_mem).2
      have htStar_nn : 0 ≤ tStar := by
        have h1 : 0 ≤ dotProduct (rowR idxStar) v - rhsR idxStar := sub_nonneg.mpr (hv idxStar)
        have h2 : 0 < -(dotProduct (rowR idxStar) d) := neg_pos.mpr hneg_star
        exact div_nonneg h1 h2.le
      let v1 : Fin (k + 1) → ℝ := v + tStar • d
      have hv1_feas : Feasible v1 := by
        intro idx
        dsimp only [v1]
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        by_cases hneg : dotProduct (rowR idx) d < 0
        · have hmem : idx ∈ decSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg⟩
          have hle : tStar ≤ stepLen idx := hidxStar_min idx hmem
          have hpos : 0 < -(dotProduct (rowR idx) d) := neg_pos.mpr hneg
          have hmul : tStar * (-(dotProduct (rowR idx) d)) ≤ dotProduct (rowR idx) v - rhsR idx :=
            (le_div_iff₀ hpos).mp hle
          linarith
        · have hge : 0 ≤ dotProduct (rowR idx) d := le_of_not_gt hneg
          have := mul_nonneg htStar_nn hge
          linarith [hv idx]
      have hspan_le : tightSpan v ≤ tightSpan v1 := by
        refine Submodule.span_mono ?_
        rintro a ⟨idx, htight, rfl⟩
        refine ⟨idx, ?_, rfl⟩
        have ha_mem : rowR idx ∈ tightSpan v := Submodule.subset_span ⟨idx, htight, rfl⟩
        dsimp only [v1]
        rw [dotProduct_add, dotProduct_smul, hd_orth _ ha_mem, smul_zero, add_zero, htight]
      have hstar_tight : dotProduct (rowR idxStar) v1 = rhsR idxStar := by
        dsimp only [v1, tStar, stepLen]
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hne : -(dotProduct (rowR idxStar) d) ≠ 0 := (neg_pos.mpr hneg_star).ne'
        have hmul :
            (dotProduct (rowR idxStar) v - rhsR idxStar) / -(dotProduct (rowR idxStar) d) *
              dotProduct (rowR idxStar) d =
            -(dotProduct (rowR idxStar) v - rhsR idxStar) := by
          rw [div_mul_eq_mul_div, div_eq_iff hne]; ring
        linarith
      have hstar_mem : rowR idxStar ∈ tightSpan v1 :=
        Submodule.subset_span ⟨idxStar, hstar_tight, rfl⟩
      have hstar_not : rowR idxStar ∉ tightSpan v := fun hmem => by
        have := hd_orth (rowR idxStar) hmem
        linarith
      have hstrict : tightSpan v < tightSpan v1 :=
        lt_of_le_of_ne hspan_le fun heq => hstar_not (heq ▸ hstar_mem)
      have hrank_lt : Module.finrank ℝ (tightSpan v) < Module.finrank ℝ (tightSpan v1) :=
        Submodule.finrank_lt_finrank_of_lt hstrict
      exact ih v1 hv1_feas (by omega)
  obtain ⟨vStar, hvStar_feas, hvStar_rank⟩ := hvertex (k + 1) u hu_feas (by omega)
  -- Extract `k + 1` linearly independent tight constraint indices via a basis of `tightSpan vStar`.
  have htop : tightSpan vStar = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hvStar_rank, Module.finrank_pi, Fintype.card_fin])
  let Tset : Set (Fin (k + 1) → ℝ) :=
    {a | ∃ idx : Idx, dotProduct (rowR idx) vStar = rhsR idx ∧ rowR idx = a}
  obtain ⟨S, hS_sub, hS_span, hS_li⟩ := exists_linearIndependent ℝ Tset
  have hS_span_top : Submodule.span ℝ S = ⊤ := by
    rw [hS_span]; exact htop
  let bS : Module.Basis S ℝ (Fin (k + 1) → ℝ) :=
    Module.Basis.mk hS_li (by rw [Subtype.range_coe_subtype]; exact hS_span_top.ge)
  have hS_fin : Finite S := Module.Finite.finite_basis bS
  let _ : Fintype S := Fintype.ofFinite S
  have hcardS : Fintype.card S = k + 1 := by
    have := Module.finrank_eq_card_basis bS
    simp only [Module.finrank_pi, Fintype.card_fin] at this
    exact this.symm
  let eS : Fin (k + 1) ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardS])
  have hidx_ex : ∀ r : Fin (k + 1),
      ∃ idx : Idx, dotProduct (rowR idx) vStar = rhsR idx ∧ rowR idx = (eS r).1 := fun r =>
    hS_sub (eS r).2
  choose idxSel hSel_tight hSel_eq using hidx_ex
  -- Integer system `A_Z * vStar = b_Z` solved via Cramer's rule.
  let AZ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := Matrix.of fun r j => rowZ (idxSel r) j
  let bZ : Fin (k + 1) → ℤ := fun r => rhsZ (idxSel r)
  let AR : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := AZ.map Int.cast
  let bR : Fin (k + 1) → ℝ := fun r => (bZ r : ℝ)
  have hAR_rows : AR.row = fun r => (eS r).1 := by
    funext r j
    have := congrFun (hSel_eq r) j
    simpa [AR, AZ, rowR] using this
  have hAR_li : LinearIndependent ℝ AR.row := by
    rw [hAR_rows]
    exact hS_li.comp eS eS.injective
  have hAR_det_ne : AR.det ≠ 0 := det_ne_zero_of_linearIndependent_rows AR hAR_li
  have hdet_cast : (AZ.det : ℝ) = AR.det := by
    simpa [AR] using (Int.castRingHom ℝ).map_det AZ
  have hAZ_det_ne : AZ.det ≠ 0 := fun h => hAR_det_ne (by rw [← hdet_cast, h, Int.cast_zero])
  have hAR_eq : AR *ᵥ vStar = bR := by
    funext r
    have hdot : (AR *ᵥ vStar) r = dotProduct (rowR (idxSel r)) vStar := rfl
    rw [hdot, hSel_tight r]
  have hcramer_R : (AR.det) • vStar = Matrix.cramer AR bR := by
    rw [Matrix.cramer_eq_adjugate_mulVec, ← hAR_eq, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  let zZ : Fin (k + 1) → ℤ := Matrix.cramer AZ bZ
  have hcramer_cast : ∀ j : Fin (k + 1), (zZ j : ℝ) = (AZ.det : ℝ) * vStar j := fun j => by
    have h1 := congrFun hcramer_R j
    simp only [Pi.smul_apply, smul_eq_mul, ← hdet_cast] at h1
    have h2 : (zZ j : ℝ) = Matrix.cramer AR bR j := by
      dsimp only [zZ]
      rw [Matrix.cramer_apply, Matrix.cramer_apply]
      have hupd : (AZ.updateCol j bZ).map (Int.castRingHom ℝ) = AR.updateCol j bR := by
        ext r c
        by_cases hcj : c = j
        · subst hcj; simp [AR, bR]
        · simp [AR, hcj]
      rw [← hupd]
      exact (Int.castRingHom ℝ).map_det (AZ.updateCol j bZ)
    rw [h2, ← h1]
  let sgn : ℤ := if 0 < AZ.det then 1 else -1
  let D : ℕ := AZ.det.natAbs
  have hD_pos : 0 < D := Int.natAbs_pos.mpr hAZ_det_ne
  have hsgn_det : sgn * AZ.det = (D : ℤ) := by
    dsimp only [sgn, D]
    split_ifs with h
    · rw [one_mul, Int.natAbs_of_nonneg h.le]
    · have hlt : AZ.det < 0 := lt_of_le_of_ne (le_of_not_gt h) hAZ_det_ne
      have := Int.ofNat_natAbs_of_nonpos hlt.le
      linarith
  have hscaled : ∀ j : Fin (k + 1), ((sgn * zZ j : ℤ) : ℝ) = (D : ℝ) * vStar j := fun j => by
    push_cast
    rw [hcramer_cast j, ← mul_assoc]
    have : (sgn : ℝ) * (AZ.det : ℝ) = (D : ℝ) := by exact_mod_cast hsgn_det
    rw [this]
  have hvStar_nn : ∀ j : Fin (k + 1), 0 ≤ vStar j := fun j => by
    have h := hvStar_feas (Sum.inl j)
    have hdot : dotProduct (rowR (Sum.inl j)) vStar = vStar j := by
      rw [dotProduct, Finset.sum_eq_single j]
      · simp [rowR, rowZ]
      · intro l _ hne; simp [rowR, rowZ, hne]
      · intro h'; exact absurd (Finset.mem_univ j) h'
    simpa [hdot, rhsR, rhsZ] using h
  have hval_nn : ∀ j : Fin (k + 1), 0 ≤ sgn * zZ j := fun j => by
    have hR : (0 : ℝ) ≤ ((sgn * zZ j : ℤ) : ℝ) := by
      rw [hscaled j]; exact mul_nonneg (Nat.cast_nonneg D) (hvStar_nn j)
    exact_mod_cast hR
  have hz_abs : ∀ j : Fin (k + 1), |zZ j| ≤ ((k + 1).factorial : ℤ) := fun j => by
    dsimp only [zZ]
    rw [Matrix.cramer_apply]
    refine det_abs_le_factorial (AZ.updateCol j bZ) fun r c => ?_
    by_cases hcj : c = j
    · subst hcj; simp [bZ, hrhsZ_bd]
    · simp [hcj, AZ, hrowZ_bd]
  let wNat (j : Fin (k + 1)) : ℕ := (sgn * zZ j).natAbs
  have hwNat_cast : ∀ j : Fin (k + 1), (wNat j : ℤ) = sgn * zZ j := fun j =>
    Int.natAbs_of_nonneg (hval_nn j)
  have hwNat_le : ∀ j : Fin (k + 1), wNat j ≤ (k + 1).factorial := fun j => by
    have h1 : (wNat j : ℤ) ≤ ((k + 1).factorial : ℤ) := by
      rw [hwNat_cast j]
      have h2 : sgn * zZ j ≤ |sgn * zZ j| := le_abs_self _
      have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> decide
      rw [abs_mul, hsgn_abs, one_mul] at h2
      exact h2.trans (hz_abs j)
    exact_mod_cast h1
  refine ⟨fun i => wNat i.castSucc, wNat (Fin.last k),
    fun i => hwNat_le i.castSucc, hwNat_le (Fin.last k), fun x => ?_⟩
  change decide (wNat (Fin.last k) ≤ ∑ i : Fin k, wNat i.castSucc * (x i).toNat) = f x
  have hfeas_x := hvStar_feas (Sum.inr x)
  have hmul_D : (D : ℝ) ≤ (D : ℝ) * dotProduct (rowR (Sum.inr x)) vStar := by
    have := mul_le_mul_of_nonneg_left hfeas_x (Nat.cast_nonneg D)
    simpa [rhsR, rhsZ] using this
  have hdot_D : (D : ℝ) * dotProduct (rowR (Sum.inr x)) vStar =
      ∑ j : Fin (k + 1), (rowZ (Sum.inr x) j : ℝ) * (wNat j : ℝ) := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcast : (wNat j : ℝ) = (D : ℝ) * vStar j := by
      have : (wNat j : ℝ) = ((sgn * zZ j : ℤ) : ℝ) := by exact_mod_cast hwNat_cast j
      rw [this, hscaled j]
    rw [hcast]; dsimp only [rowR]; ring
  rw [hdot_D, Fin.sum_univ_castSucc] at hmul_D
  dsimp only [rowZ] at hmul_D
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last] at hmul_D
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
  cases hfx : f x with
  | true =>
    simp only [hfx, ↓reduceIte, Int.cast_natCast, Int.cast_neg, Int.cast_one, neg_one_mul] at hmul_D
    have hreal : (wNat (Fin.last k) : ℝ) ≤
      ∑ i : Fin k, (wNat i.castSucc : ℝ) * ((x i).toNat : ℝ) := by
      have hcomm : ∑ i : Fin k, ((x i).toNat : ℝ) * (wNat i.castSucc : ℝ) =
          ∑ i : Fin k, (wNat i.castSucc : ℝ) * ((x i).toNat : ℝ) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      linarith
    have hnat : wNat (Fin.last k) ≤ ∑ i : Fin k, wNat i.castSucc * (x i).toNat := by
      exact_mod_cast hreal
    simp [hnat]
  | false =>
    simp only [hfx, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_natCast, Int.cast_one,
      one_mul] at hmul_D
    have hreal : (∑ i : Fin k, (wNat i.castSucc : ℝ) * ((x i).toNat : ℝ)) + 1 ≤
        (wNat (Fin.last k) : ℝ) := by
      have hcomm : ∑ i : Fin k, -((x i).toNat : ℝ) * (wNat i.castSucc : ℝ) =
          -(∑ i : Fin k, (wNat i.castSucc : ℝ) * ((x i).toNat : ℝ)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      linarith
    have hnat : (∑ i : Fin k, wNat i.castSucc * (x i).toNat) + 1 ≤ wNat (Fin.last k) := by
      exact_mod_cast hreal
    simp [show ¬(wNat (Fin.last k) ≤ ∑ i : Fin k, wNat i.castSucc * (x i).toNat) by omega]

end Papers.arxiv_2601_03243
