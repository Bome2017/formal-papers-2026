module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj,
   "Distributional Quantum Query Complexity", arXiv:2610.06835,
   https://arxiv.org/abs/2610.06835. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06835.Delta2Gamma2Connection
public import Papers.arxiv_2610_06835.DistAdversaryDirectSum
public import Papers.arxiv_2610_06835.StateConversion
public import Papers.arxiv_2610_06835.DecisionSign
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Distributional Multiplicative $\gamma_2$ Measure and XOR Lemma

This module formalizes Sections 8.2–8.3 of arXiv:2610.06835 ("Distributional Quantum Query
Complexity"):

- **Basic properties of $\bar{\delta}_2^\mu$** (`prop:avgdelta2-properties`): symmetry,
  scalability, exact $k$-fold tensorization, support restriction, nonnegativity and vanishing,
  and lower semicontinuity (`distDelta2_symm`, `distDelta2_smul`, `distDelta2_tensorPow`,
  `distDelta2_support_restriction`, `distDelta2_nonneg`, `distDelta2_eq_zero_iff`,
  `distDelta2_lowerSemicontinuousOn`, `avgdelta2_properties`).
- **Query complexity lower and upper bounds** (`lem:filtered-delta2-lowerbound`,
  `lem:filtered-delta2-upperbound`): `filtered_delta2_lowerbound` and `filtered_delta2_upperbound`.
- **Decision problem characterization and distributional XOR lemma**
  (`lem:decision-delta2-bounds`, `thm:distributional-xor`): `decision_delta2_bounds` and
  `distributional_xor`.
-/

namespace Papers.arxiv_2610_06835

open Matrix Cslib.Quantum Filter
open scoped MatrixOrder ComplexOrder Topology

public section

/-! ### Auxiliary lemmas on tensor powers, support restriction, and query algorithms -/

section AuxHelpers

lemma signFilterMat_prodInp {Dom ι : Type*} (inp : Dom → ι → Bool) (k : ℕ) (p : Fin k × ι) :
    signFilterMat (prodInp k inp) p =
      matTensor (fun r : Fin k => if r = p.1 then signFilterMat inp p.2 else allOnes Dom) := by
  ext x y
  simp only [matTensor_apply]
  rw [Finset.prod_eq_single p.1]
  · by_cases h : inp (x p.1) p.2 = inp (y p.1) p.2 <;> simp [signFilterMat_apply, prodInp_apply, h]
  · intro r _ hr; simp [hr, allOnes_apply]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma matTensorPow_hadamard {Dom : Type*} (k : ℕ) (A B : Matrix Dom Dom ℂ) :
    matTensorPow k (A ⊙ B) = matTensorPow k A ⊙ matTensorPow k B := by
  ext x y
  simp only [matTensorPow_apply, Matrix.hadamard_apply, Finset.prod_mul_distrib]

lemma matTensorPow_smul {Dom : Type*} (k : ℕ) (a : ℂ) (A : Matrix Dom Dom ℂ) :
    matTensorPow k (a • A) = (a ^ k) • matTensorPow k A := by
  ext x y
  simp only [matTensorPow_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma posSemidef_finset_sum' {Dom κ : Type*} {s : Finset κ}
    {f : κ → Matrix Dom Dom ℂ} (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma hadamard_subIndicator_distProj_supp {Dom : Type*} {μ : Dom → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (M : Matrix Dom Dom ℂ) :
    (M ⊙ subIndicator {x : Dom | 0 < μ x}) ⊙ distProj μ = M ⊙ distProj μ := by
  classical
  ext x y
  simp only [Matrix.hadamard_apply, subIndicator_apply, distProj_apply]
  by_cases hx : 0 < μ x
  · by_cases hy : 0 < μ y
    · simp [hx, hy]
    · have hy0 : μ y = 0 := le_antisymm (not_lt.mp hy) (hμ y)
      simp [hx, hy0]
  · have hx0 : μ x = 0 := le_antisymm (not_lt.mp hx) (hμ x)
    simp [hx0]

/-- Empty-filter filtered fidelity equals `rootFidelity`. -/
lemma filteredFidelity_empty {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : 1 ≤ c) {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    filteredFidelity c A B (Empty.elim : Empty → Matrix ι ι ℂ) = rootFidelity A B := by
  refine le_antisymm ?_ (rootFidelity_le_filteredFidelity hc hA hB (fun i => i.elim))
  rw [alberti_sqrt hA hB]
  simp only [filteredFidelity_def]
  refine le_csInf ?_ ?_
  · exact ⟨Real.sqrt (hsInnerRe 1 A * hsInnerRe 1 B), 1, Matrix.PosDef.one, by simp⟩
  · rintro _ ⟨Γ, hΓ, rfl⟩
    exact csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact Real.sqrt_nonneg _⟩
      ⟨Γ, hΓ, fun i => i.elim, rfl⟩

/-- `rootFidelity` is invariant under restricting to a principal submatrix supporting both
arguments. -/
lemma rootFidelity_hadamard_subIndicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (S : Set ι) [DecidablePred (· ∈ S)] :
    rootFidelity (A ⊙ subIndicator S) (B ⊙ subIndicator S) =
      rootFidelity (A.submatrix (Subtype.val : S → ι) Subtype.val)
        (B.submatrix (Subtype.val : S → ι) Subtype.val) := by
  have h1 := filteredFidelity_hadamard_subIndicator (c := 2) (by norm_num) hA hB
    (P := (Empty.elim : Empty → Matrix ι ι ℂ)) (fun i => i.elim) S
  have hAS : (A ⊙ subIndicator S).PosSemidef := hA.hadamard (subIndicator_posSemidef S)
  have hBS : (B ⊙ subIndicator S).PosSemidef := hB.hadamard (subIndicator_posSemidef S)
  rw [filteredFidelity_empty (by norm_num) hAS hBS] at h1
  have hEmpty : (fun i : Empty => (Empty.elim i : Matrix ι ι ℂ).submatrix
      (Subtype.val : S → ι) Subtype.val) = (Empty.elim : Empty → Matrix S S ℂ) :=
    funext fun i => i.elim
  rw [hEmpty, filteredFidelity_empty (by norm_num) (hA.submatrix _) (hB.submatrix _)] at h1
  exact h1

/-- Extending a `QueryAlgorithm` from a subtype `S ⊆ Dom` to all of `Dom` preserves its Gram
matrix on `S × S`. -/
lemma canConvert_extend_subtype {Dom ι : Type*} [Finite Dom] [Fintype ι] [DecidableEq ι]
    {inp : Dom → ι → Bool} (S : Set Dom) {ΨS : Matrix S S ℂ} {T : ℕ}
    (hConv : CanConvert (inp ∘ (Subtype.val : S → Dom)) (allOnes S) ΨS T) :
    ∃ Ψ : Matrix Dom Dom ℂ,
      IsGramMatrix Ψ ∧ CanConvert inp (allOnes Dom) Ψ T ∧
      Ψ.submatrix (Subtype.val : S → Dom) Subtype.val = ΨS := by
  classical
  obtain ⟨d, algS, hgramS⟩ := (canConvert_allOnes_iff _ _ _).mp hConv
  let alg : QueryAlgorithm inp T d := ⟨algS.unitaries, algS.unitary_mem⟩
  have hexec : ∀ (x : S) (t : ℕ) (ht : t ≤ T),
      QueryAlgorithm.execOn inp alg.unitaries x.1 t ht =
        QueryAlgorithm.execOn (inp ∘ Subtype.val) algS.unitaries x t ht := by
    intro x t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      simp only [QueryAlgorithm.execOn_succ, alg]
      rw [ih (Nat.le_of_succ_le ht)]
      rfl
  refine ⟨alg.gramMat, alg.gramMat_isGramMatrix, (canConvert_allOnes_iff _ _ _).mpr ⟨d, alg, rfl⟩,
    ?_⟩
  rw [← hgramS]
  ext x y
  simp only [Matrix.submatrix_apply, QueryAlgorithm.gramMat_def, QueryAlgorithm.gramMatAt_apply,
    QueryAlgorithm.stateAt_def, QueryAlgorithm.execUpTo_def]
  rw [hexec x T le_rfl, hexec y T le_rfl]

/-- `distDelta2` is never `⊥`. -/
lemma distDelta2_ne_bot {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom]
    (inp : Dom → ι → Bool) (μ : Dom → ℝ) (A B : Matrix Dom Dom ℂ) :
    distDelta2 inp μ A B ≠ ⊥ := by
  intro hbot
  have h2 := le_distDelta2_of_gt_one inp μ A B (c := 2) (by norm_num)
  rw [hbot] at h2
  dsimp only at h2
  split_ifs at h2
  · exact absurd h2 (not_le_of_gt bot_lt_top)
  · exact absurd h2 (not_le_of_gt (EReal.bot_lt_coe _))

end AuxHelpers

/-! ### Proposition 8.5 (`prop:avgdelta2-properties`): Basic properties of `distDelta2` -/

section AvgDelta2Properties

/-- Item (i) of `prop:avgdelta2-properties`: symmetry. -/
theorem distDelta2_symm {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom]
    (inp : Dom → ι → Bool) {μ : Dom → ℝ} (_hμ : ∀ x, 0 ≤ μ x)
    {A B : Matrix Dom Dom ℂ} (_hA : A.PosSemidef) (_hB : B.PosSemidef) :
    distDelta2 inp μ A B = distDelta2 inp μ B A := by
  simp only [distDelta2_def]
  refine iSup_congr fun c => iSup_congr fun hc => ?_
  have hsym := filteredFidelity_signFilter_symm (le_of_lt hc) inp
    (A ⊙ distProj μ) (B ⊙ distProj μ)
  simp only [hsym]

/-- Item (ii) of `prop:avgdelta2-properties`: scalability. -/
theorem distDelta2_smul {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom]
    (inp : Dom → ι → Bool) {μ : Dom → ℝ} (_hμ : ∀ x, 0 ≤ μ x)
    {A B : Matrix Dom Dom ℂ} (_hA : A.PosSemidef) (_hB : B.PosSemidef)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    distDelta2 inp μ ((a : ℂ) • A) ((b : ℂ) • B) =
        distDelta2 inp μ A (((a * b : ℝ) : ℂ) • B) ∧
      distDelta2 inp μ A (((a * b : ℝ) : ℂ) • B) =
        distDelta2 inp μ (((a * b : ℝ) : ℂ) • A) B := by
  have hsmul_had : ∀ (r : ℝ) (M : Matrix Dom Dom ℂ),
      ((r : ℂ) • M) ⊙ distProj μ = (r : ℂ) • (M ⊙ distProj μ) := fun r M => by
    ext x y; simp [Matrix.hadamard_apply, mul_assoc]
  have hF1 : ∀ c : ℝ, 1 < c →
      filteredFidelity c (((a : ℂ) • A) ⊙ distProj μ) (((b : ℂ) • B) ⊙ distProj μ)
          (signFilterMat inp) =
        filteredFidelity c (A ⊙ distProj μ) ((((a * b : ℝ) : ℂ) • B) ⊙ distProj μ)
          (signFilterMat inp) := fun c hc => by
    rw [hsmul_had, hsmul_had, hsmul_had]
    rw [filteredFidelity_smul (le_of_lt hc) (signFilterMat_isGramMatrix inp)
      (le_of_lt ha) (le_of_lt hb)]
    have h1 := filteredFidelity_smul (le_of_lt hc) (A := A ⊙ distProj μ) (B := B ⊙ distProj μ)
      (signFilterMat_isGramMatrix inp) zero_le_one (le_of_lt (mul_pos ha hb))
    simp only [Complex.ofReal_one, one_smul, one_mul] at h1
    rw [h1]
  have hF2 : ∀ c : ℝ, 1 < c →
      filteredFidelity c (A ⊙ distProj μ) ((((a * b : ℝ) : ℂ) • B) ⊙ distProj μ)
          (signFilterMat inp) =
        filteredFidelity c ((((a * b : ℝ) : ℂ) • A) ⊙ distProj μ) (B ⊙ distProj μ)
          (signFilterMat inp) := fun c hc => by
    rw [hsmul_had, hsmul_had]
    have h1 := filteredFidelity_smul (le_of_lt hc) (A := A ⊙ distProj μ) (B := B ⊙ distProj μ)
      (signFilterMat_isGramMatrix inp) zero_le_one (le_of_lt (mul_pos ha hb))
    have h2 := filteredFidelity_smul (le_of_lt hc) (A := A ⊙ distProj μ) (B := B ⊙ distProj μ)
      (signFilterMat_isGramMatrix inp) (le_of_lt (mul_pos ha hb)) zero_le_one
    simp only [Complex.ofReal_one, one_smul, one_mul, mul_one] at h1 h2
    rw [h1, h2]
  constructor
  · simp only [distDelta2_def]
    exact iSup_congr fun c => iSup_congr fun hc => by simp only [hF1 c hc]
  · simp only [distDelta2_def]
    exact iSup_congr fun c => iSup_congr fun hc => by simp only [hF2 c hc]

/-- Item (iii) of `prop:avgdelta2-properties`: exact `k`-fold tensorization (`k ≥ 1`). -/
theorem distDelta2_tensorPow {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom] [Finite ι]
    (inp : Dom → ι → Bool) {μ : Dom → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {A B : Matrix Dom Dom ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {k : ℕ} (hk : 1 ≤ k) :
    distDelta2 (prodInp k inp) (prodProbDist k μ) (matTensorPow k A) (matTensorPow k B) =
      (k : EReal) * distDelta2 inp μ A B := by
  have hμpsd := distProj_posSemidef μ
  have hA' : (A ⊙ distProj μ).PosSemidef := hA.hadamard hμpsd
  have hB' : (B ⊙ distProj μ).PosSemidef := hB.hadamard hμpsd
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hk_ne : k ≠ 0 := by omega
  have hk_epos : (0 : EReal) < (k : EReal) := by exact_mod_cast hk_pos
  have hF_pow : ∀ c : ℝ, 1 < c →
      filteredFidelity c (matTensorPow k A ⊙ distProj (prodProbDist k μ))
          (matTensorPow k B ⊙ distProj (prodProbDist k μ)) (signFilterMat (prodInp k inp)) =
        (filteredFidelity c (A ⊙ distProj μ) (B ⊙ distProj μ) (signFilterMat inp)) ^ k := by
    intro c hc
    rw [distProj_prodProbDist hμ k, ← matTensorPow_hadamard, ← matTensorPow_hadamard]
    have hPeq : signFilterMat (prodInp k inp) =
        fun p : Fin k × ι =>
          matTensor (fun r : Fin k => if r = p.1 then signFilterMat inp p.2 else allOnes Dom) :=
      funext (signFilterMat_prodInp inp k)
    rw [hPeq]
    exact filteredFidelity_matTensorPow hc hA' hB' (signFilterMat_isGramMatrix inp) k hk
  have hterm : ∀ c : ℝ, 1 < c →
      (let fk := filteredFidelity c (matTensorPow k A ⊙ distProj (prodProbDist k μ))
          (matTensorPow k B ⊙ distProj (prodProbDist k μ)) (signFilterMat (prodInp k inp))
        if fk = 0 then (⊤ : EReal) else (((-2 * Real.log fk / Real.log c : ℝ) : EReal))) =
      (k : EReal) *
        (let f := filteredFidelity c (A ⊙ distProj μ) (B ⊙ distProj μ) (signFilterMat inp)
          if f = 0 then (⊤ : EReal) else (((-2 * Real.log f / Real.log c : ℝ) : EReal))) := by
    intro c hc
    dsimp only
    rw [hF_pow c hc]
    by_cases hf : filteredFidelity c (A ⊙ distProj μ) (B ⊙ distProj μ) (signFilterMat inp) = 0
    · simp only [hf, zero_pow hk_ne, ↓reduceIte]
      exact (EReal.mul_top_of_pos hk_epos).symm
    · have hfk : (filteredFidelity c (A ⊙ distProj μ) (B ⊙ distProj μ)
          (signFilterMat inp)) ^ k ≠ 0 := pow_ne_zero k hf
      simp only [hf, hfk, ↓reduceIte, Real.log_pow]
      have hcast : (k : EReal) = ((k : ℝ) : EReal) := rfl
      rw [hcast, ← EReal.coe_mul]
      congr 1; ring
  refine le_antisymm ?_ ?_
  · simp only [distDelta2_def]
    refine iSup₂_le fun c hc => ?_
    rw [hterm c hc]
    exact mul_le_mul_of_nonneg_left (le_distDelta2_of_gt_one inp μ A B hc) (le_of_lt hk_epos)
  · by_cases htop : distDelta2 inp μ A B = ⊤
    · rw [htop, EReal.mul_top_of_pos hk_epos, top_le_iff]
      by_contra hntop
      have hnbot := distDelta2_ne_bot (prodInp k inp) (prodProbDist k μ)
        (matTensorPow k A) (matTensorPow k B)
      set M : ℝ := (distDelta2 (prodInp k inp) (prodProbDist k μ)
        (matTensorPow k A) (matTensorPow k B)).toReal
      have hM : distDelta2 (prodInp k inp) (prodProbDist k μ)
          (matTensorPow k A) (matTensorPow k B) ≤ (M : EReal) := by
        rw [EReal.coe_toReal hntop hnbot]
      have hle_M : distDelta2 inp μ A B ≤ ((M / (k : ℝ) : ℝ) : EReal) := by
        rw [distDelta2_le_coe_iff]
        intro c hc
        have hck := (distDelta2_le_coe_iff _ _ _ _ M).mp hM c hc
        dsimp only at hck ⊢
        rw [hF_pow c hc] at hck
        have hfne : filteredFidelity c (A ⊙ distProj μ) (B ⊙ distProj μ)
            (signFilterMat inp) ≠ 0 := fun h => hck.1 (by rw [h, zero_pow hk_ne])
        refine ⟨hfne, ?_⟩
        rw [Real.log_pow] at hck
        rw [le_div_iff₀ hk_pos]
        have hrew : -2 * Real.log (filteredFidelity c (A ⊙ distProj μ) (B ⊙ distProj μ)
            (signFilterMat inp)) / Real.log c * (k : ℝ) =
            -2 * ((k : ℝ) * Real.log (filteredFidelity c (A ⊙ distProj μ) (B ⊙ distProj μ)
              (signFilterMat inp))) / Real.log c := by ring
        linarith [hck.2]
      rw [htop] at hle_M
      exact not_le_of_gt (EReal.coe_lt_top (M / (k : ℝ))) hle_M
    · have hbot := distDelta2_ne_bot inp μ A B
      set d : ℝ := (distDelta2 inp μ A B).toReal
      have hd_eq : distDelta2 inp μ A B = (d : EReal) := (EReal.coe_toReal htop hbot).symm
      rw [hd_eq]
      have hcast : (k : EReal) * (d : EReal) = (((k : ℝ) * d : ℝ) : EReal) := by
        have hk_cast : (k : EReal) = ((k : ℝ) : EReal) := rfl
        rw [hk_cast, ← EReal.coe_mul]
      rw [hcast]
      by_contra hlt
      rw [not_le] at hlt
      have hntop_k : distDelta2 (prodInp k inp) (prodProbDist k μ)
          (matTensorPow k A) (matTensorPow k B) ≠ ⊤ :=
        ne_of_lt (hlt.trans (EReal.coe_lt_top _))
      have hnbot_k := distDelta2_ne_bot (prodInp k inp) (prodProbDist k μ)
        (matTensorPow k A) (matTensorPow k B)
      set v : ℝ := (distDelta2 (prodInp k inp) (prodProbDist k μ)
        (matTensorPow k A) (matTensorPow k B)).toReal
      have hv_eq : distDelta2 (prodInp k inp) (prodProbDist k μ)
          (matTensorPow k A) (matTensorPow k B) = (v : EReal) :=
        (EReal.coe_toReal hntop_k hnbot_k).symm
      have hv_lt : v < (k : ℝ) * d := EReal.coe_lt_coe_iff.mp (hv_eq ▸ hlt)
      have hle_div : distDelta2 inp μ A B ≤ ((v / (k : ℝ) : ℝ) : EReal) := by
        rw [distDelta2_le_coe_iff]
        intro c hc
        have hck := (distDelta2_le_coe_iff _ _ _ _ v).mp (le_of_eq hv_eq) c hc
        dsimp only at hck ⊢
        rw [hF_pow c hc] at hck
        have hfne : filteredFidelity c (A ⊙ distProj μ) (B ⊙ distProj μ)
            (signFilterMat inp) ≠ 0 := fun h => hck.1 (by rw [h, zero_pow hk_ne])
        refine ⟨hfne, ?_⟩
        rw [Real.log_pow] at hck
        rw [le_div_iff₀ hk_pos]
        have hrew : -2 * Real.log (filteredFidelity c (A ⊙ distProj μ) (B ⊙ distProj μ)
            (signFilterMat inp)) / Real.log c * (k : ℝ) =
            -2 * ((k : ℝ) * Real.log (filteredFidelity c (A ⊙ distProj μ) (B ⊙ distProj μ)
              (signFilterMat inp))) / Real.log c := by ring
        linarith [hck.2]
      rw [hd_eq, EReal.coe_le_coe_iff, le_div_iff₀ hk_pos] at hle_div
      linarith

/-- Item (iv) of `prop:avgdelta2-properties`: support restriction. -/
theorem distDelta2_support_restriction {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom]
    (inp : Dom → ι → Bool) {μ : Dom → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {A B : Matrix Dom Dom ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    [DecidablePred (· ∈ {x : Dom | 0 < μ x})] :
    let S : Set Dom := {x : Dom | 0 < μ x}
    distDelta2 inp μ A B = distDelta2 inp μ (A ⊙ subIndicator S) (B ⊙ subIndicator S) ∧
      distDelta2 inp μ (A ⊙ subIndicator S) (B ⊙ subIndicator S) =
        distDelta2 (inp ∘ (Subtype.val : S → Dom)) (μ ∘ (Subtype.val : S → Dom))
          (A.submatrix Subtype.val Subtype.val) (B.submatrix Subtype.val Subtype.val) := by
  intro S
  have hAeq : (A ⊙ subIndicator S) ⊙ distProj μ = A ⊙ distProj μ :=
    hadamard_subIndicator_distProj_supp hμ A
  have hBeq : (B ⊙ subIndicator S) ⊙ distProj μ = B ⊙ distProj μ :=
    hadamard_subIndicator_distProj_supp hμ B
  constructor
  · simp only [distDelta2_def]; simp only [hAeq, hBeq]
  · simp only [distDelta2_def]
    refine iSup_congr fun c => iSup_congr fun hc => ?_
    have hA' : (A ⊙ distProj μ).PosSemidef := hA.hadamard (distProj_posSemidef μ)
    have hB' : (B ⊙ distProj μ).PosSemidef := hB.hadamard (distProj_posSemidef μ)
    have hsubA : (A ⊙ subIndicator S) ⊙ distProj μ = (A ⊙ distProj μ) ⊙ subIndicator S := by
      ext x y; simp only [Matrix.hadamard_apply]; ring
    have hsubB : (B ⊙ subIndicator S) ⊙ distProj μ = (B ⊙ distProj μ) ⊙ subIndicator S := by
      ext x y; simp only [Matrix.hadamard_apply]; ring
    have hF := filteredFidelity_hadamard_subIndicator (le_of_lt hc) hA' hB'
      (signFilterMat_isGramMatrix inp) S
    have hsub_A : (A ⊙ distProj μ).submatrix (Subtype.val : S → Dom) Subtype.val =
        A.submatrix Subtype.val Subtype.val ⊙ distProj (μ ∘ (Subtype.val : S → Dom)) := by
      ext x y; rfl
    have hsub_B : (B ⊙ distProj μ).submatrix (Subtype.val : S → Dom) Subtype.val =
        B.submatrix Subtype.val Subtype.val ⊙ distProj (μ ∘ (Subtype.val : S → Dom)) := by
      ext x y; rfl
    have hsub_P : (fun i : ι => (signFilterMat inp i).submatrix
        (Subtype.val : S → Dom) Subtype.val) = signFilterMat (inp ∘ (Subtype.val : S → Dom)) := by
      funext i; ext x y; rfl
    rw [hsubA, hsubB, hF, hsub_A, hsub_B, hsub_P]

/-- Item (v) of `prop:avgdelta2-properties` (part 1): nonnegativity `0 ≤ distDelta2`. -/
theorem distDelta2_nonneg {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom]
    (inp : Dom → ι → Bool) (μ : Dom → ℝ)
    {A B : Matrix Dom Dom ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (0 : EReal) ≤ distDelta2 inp μ A B := by
  have hA' : (A ⊙ distProj μ).PosSemidef := hA.hadamard (distProj_posSemidef μ)
  have hB' : (B ⊙ distProj μ).PosSemidef := hB.hadamard (distProj_posSemidef μ)
  by_cases htop : distDelta2 inp μ A B = ⊤
  · rw [htop]; exact le_top
  have hbot := distDelta2_ne_bot inp μ A B
  set d : ℝ := (distDelta2 inp μ A B).toReal
  have hd_eq : distDelta2 inp μ A B = (d : EReal) := (EReal.coe_toReal htop hbot).symm
  rw [hd_eq, ← EReal.coe_zero, EReal.coe_le_coe_iff]
  have htrA : 0 ≤ (A ⊙ distProj μ).trace.re := by
    simpa [hsInnerRe_def,
      hsInner_def] using hsInnerRe_nonneg_of_posSemidef Matrix.PosSemidef.one hA'
  have htrB : 0 ≤ (B ⊙ distProj μ).trace.re := by
    simpa [hsInnerRe_def,
      hsInner_def] using hsInnerRe_nonneg_of_posSemidef Matrix.PosSemidef.one hB'
  -- Upper bound F_c ≤ √(Tr A' * Tr B') from Γ = 1
  have hF_ub : ∀ c : ℝ, 1 < c →
      filteredFidelity c (A ⊙ distProj μ) (B ⊙ distProj μ) (signFilterMat inp) ≤
        Real.sqrt ((A ⊙ distProj μ).trace.re * (B ⊙ distProj μ).trace.re) := by
    intro c hc
    have h1 := filteredFidelity_le_of_posDef (A := A ⊙ distProj μ)
      (B := B ⊙ distProj μ) (P := signFilterMat inp) Matrix.PosDef.one (fun i => by
        have h1P : (1 : Matrix Dom Dom ℂ) ⊙ signFilterMat inp i = 1 := by
          ext x y; by_cases hxy : x = y
          · subst hxy; simp [signFilterMat_apply]
          · simp [Matrix.hadamard_apply, hxy]
        rw [h1P, Matrix.le_iff]
        have hrew : (c : ℂ) • (1 : Matrix Dom Dom ℂ) - 1 =
            ((c - 1 : ℝ) : ℂ) • (1 : Matrix Dom Dom ℂ) := by
          ext x y; by_cases hxy : x = y <;> simp [hxy]
        rw [hrew]
        exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by linarith)))
    simpa [hsInnerRe_def, hsInner_def] using h1
  have hprod_pos : 0 < (A ⊙ distProj μ).trace.re * (B ⊙ distProj μ).trace.re := by
    have h2 := (distDelta2_le_coe_iff inp μ A B d).mp (le_of_eq hd_eq) 2 (by norm_num)
    have hF_nn := filteredFidelity_nonneg (by norm_num : (1 : ℝ) ≤ 2) (A ⊙ distProj μ)
      (B ⊙ distProj μ) (signFilterMat_isGramMatrix inp)
    have hF_pos : 0 < filteredFidelity 2 (A ⊙ distProj μ) (B ⊙ distProj μ) (signFilterMat inp) :=
      lt_of_le_of_ne hF_nn (Ne.symm h2.1)
    have hsq_pos : 0 < Real.sqrt ((A ⊙ distProj μ).trace.re * (B ⊙ distProj μ).trace.re) :=
      lt_of_lt_of_le hF_pos (hF_ub 2 (by norm_num))
    exact Real.sqrt_pos.mp hsq_pos
  set M : ℝ := -Real.log ((A ⊙ distProj μ).trace.re * (B ⊙ distProj μ).trace.re)
  by_contra hneg
  push Not at hneg
  let t : ℝ := max 1 (|M| / (-d) + 1)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c : ℝ := Real.exp t
  have hc : 1 < c := Real.one_lt_exp_iff.mpr ht_pos
  have hlogc : Real.log c = t := Real.log_exp t
  have hc_le := (distDelta2_le_coe_iff inp μ A B d).mp (le_of_eq hd_eq) c hc
  have hF_pos : 0 < filteredFidelity c (A ⊙ distProj μ) (B ⊙ distProj μ) (signFilterMat inp) :=
    lt_of_le_of_ne (filteredFidelity_nonneg (le_of_lt hc) _ _ (signFilterMat_isGramMatrix inp))
      (Ne.symm hc_le.1)
  have hlog_le : Real.log (filteredFidelity c (A ⊙ distProj μ) (B ⊙ distProj μ)
        (signFilterMat inp)) ≤
      Real.log (Real.sqrt ((A ⊙ distProj μ).trace.re * (B ⊙ distProj μ).trace.re)) :=
    Real.log_le_log hF_pos (hF_ub c hc)
  have hM_le : M ≤ -2 * Real.log (filteredFidelity c (A ⊙ distProj μ) (B ⊙ distProj μ)
      (signFilterMat inp)) := by
    rw [Real.log_sqrt (le_of_lt hprod_pos)] at hlog_le
    dsimp only [M]; linarith
  have hMdiv_le : M / t ≤ d := by
    rw [← hlogc]
    exact (div_le_div_of_nonneg_right hM_le (le_of_lt (Real.log_pos hc))).trans hc_le.2
  have ht_gt : |M| / (-d) < t := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have h1 : |M| < t * (-d) := (div_lt_iff₀ (by linarith : 0 < -d)).mp ht_gt
  have h3 : -|M| ≤ M := neg_abs_le M
  have h4 : M ≤ d * t := (div_le_iff₀ ht_pos).mp hMdiv_le
  linarith

/-- Item (v) of `prop:avgdelta2-properties` (part 2): vanishing characterization. -/
theorem distDelta2_eq_zero_iff {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom]
    (inp : Dom → ι → Bool) (μ : Dom → ℝ)
    {A B : Matrix Dom Dom ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    distDelta2 inp μ A B = 0 ↔ 1 ≤ rootFidelity (A ⊙ distProj μ) (B ⊙ distProj μ) := by
  have hA' : (A ⊙ distProj μ).PosSemidef := hA.hadamard (distProj_posSemidef μ)
  have hB' : (B ⊙ distProj μ).PosSemidef := hB.hadamard (distProj_posSemidef μ)
  constructor
  · intro h0
    have hge1 : ∀ c : ℝ, 1 < c →
        1 ≤ filteredFidelity c (A ⊙ distProj μ) (B ⊙ distProj μ) (signFilterMat inp) := by
      intro c hc
      have hle := (distDelta2_le_coe_iff inp μ A B 0).mp (le_of_eq h0) c hc
      have hF_pos : 0 < filteredFidelity c (A ⊙ distProj μ) (B ⊙ distProj μ)
          (signFilterMat inp) :=
        lt_of_le_of_ne (filteredFidelity_nonneg (le_of_lt hc) _ _ (signFilterMat_isGramMatrix inp))
          (Ne.symm hle.1)
      have hlog_nn : 0 ≤ Real.log (filteredFidelity c (A ⊙ distProj μ) (B ⊙ distProj μ)
          (signFilterMat inp)) := by
        have h := (div_le_iff₀ (Real.log_pos hc)).mp hle.2
        linarith
      rwa [Real.log_nonneg_iff hF_pos] at hlog_nn
    have htend := tendsto_filteredFidelity_atTop hA' hB' (signFilterMat_isGramMatrix inp)
    exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨2, fun c hc => hge1 c (by linarith)⟩)
  · intro hF1
    refine le_antisymm ?_ (distDelta2_nonneg inp μ hA hB)
    rw [← EReal.coe_zero, distDelta2_le_coe_iff]
    intro c hc
    have hFc_ge : 1 ≤ filteredFidelity c (A ⊙ distProj μ) (B ⊙ distProj μ) (signFilterMat inp) :=
      hF1.trans (rootFidelity_le_filteredFidelity (le_of_lt hc) hA' hB'
        (signFilterMat_isGramMatrix inp))
    refine ⟨by linarith, ?_⟩
    have hlog_nn : 0 ≤ Real.log (filteredFidelity c (A ⊙ distProj μ) (B ⊙ distProj μ)
        (signFilterMat inp)) := Real.log_nonneg hFc_ge
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt (Real.log_pos hc))

/-- Item (vi) of `prop:avgdelta2-properties`: lower semicontinuity of
`(A, B) ↦ distDelta2 inp μ A B` on PSD matrix pairs. -/
theorem distDelta2_lowerSemicontinuousOn {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom] [Finite ι]
    (inp : Dom → ι → Bool) (μ : Dom → ℝ) :
    LowerSemicontinuousOn
      (fun p : Matrix Dom Dom ℂ × Matrix Dom Dom ℂ => distDelta2 inp μ p.1 p.2)
      {p | p.1.PosSemidef ∧ p.2.PosSemidef} := by
  let S : Set (Matrix Dom Dom ℂ × Matrix Dom Dom ℂ) := {p | p.1.PosSemidef ∧ p.2.PosSemidef}
  intro p hp y hy
  -- Find c > 1 where the c-th term in the supremum exceeds y
  have hex : ∃ c : ℝ, 1 < c ∧
      y < (let f := filteredFidelity c (p.1 ⊙ distProj μ) (p.2 ⊙ distProj μ) (signFilterMat inp)
        if f = 0 then (⊤ : EReal) else (((-2 * Real.log f / Real.log c : ℝ) : EReal))) := by
    by_contra hall
    push Not at hall
    have hle : distDelta2 inp μ p.1 p.2 ≤ y := iSup₂_le hall
    exact not_le_of_gt hy hle
  obtain ⟨c, hc, hy_lt⟩ := hex
  have hlogc_pos : 0 < Real.log c := Real.log_pos hc
  -- Continuity of q ↦ filteredFidelity c (q.1 ⊙ distProj μ) (q.2 ⊙ distProj μ) on S
  let φ : Matrix Dom Dom ℂ × Matrix Dom Dom ℂ → (Matrix Dom Dom ℂ × Matrix Dom Dom ℂ) × ℝ :=
    fun q => ((q.1 ⊙ distProj μ, q.2 ⊙ distProj μ), c)
  have hφ_cont : Continuous φ := by
    refine Continuous.prodMk (Continuous.prodMk ?_ ?_) continuous_const
    · exact continuous_pi fun x => continuous_pi fun y =>
        (((continuous_apply y).comp ((continuous_apply x).comp continuous_fst)).mul
          continuous_const)
    · exact continuous_pi fun x => continuous_pi fun y =>
        (((continuous_apply y).comp ((continuous_apply x).comp continuous_snd)).mul
          continuous_const)
  have hφ_maps : Set.MapsTo φ S {r | r.1.1.PosSemidef ∧ r.1.2.PosSemidef ∧ 1 < r.2} :=
    fun q hq => ⟨hq.1.hadamard (distProj_posSemidef μ), hq.2.hadamard (distProj_posSemidef μ), hc⟩
  have hg_nhds : ContinuousWithinAt
      (fun q : Matrix Dom Dom ℂ × Matrix Dom Dom ℂ =>
        filteredFidelity c (q.1 ⊙ distProj μ) (q.2 ⊙ distProj μ) (signFilterMat inp)) S p :=
    (continuousOn_filteredFidelity (signFilterMat_isGramMatrix inp) (φ p) (hφ_maps hp)).comp
      hφ_cont.continuousWithinAt hφ_maps
  -- Case split on y
  induction y using EReal.rec with
  | bot =>
    exact Filter.Eventually.of_forall fun q =>
      lt_of_le_of_ne bot_le (distDelta2_ne_bot _ _ _ _).symm
  | coe r =>
    have hthresh_pos : 0 < Real.exp (-(r * Real.log c) / 2) := Real.exp_pos _
    have hgp_lt : filteredFidelity c (p.1 ⊙ distProj μ) (p.2 ⊙ distProj μ) (signFilterMat inp) <
        Real.exp (-(r * Real.log c) / 2) := by
      dsimp only at hy_lt
      by_cases h0 : filteredFidelity c (p.1 ⊙ distProj μ) (p.2 ⊙ distProj μ)
          (signFilterMat inp) = 0
      · rw [h0]; exact hthresh_pos
      · simp only [h0, ↓reduceIte] at hy_lt
        have hr_lt : r < -2 * Real.log (filteredFidelity c (p.1 ⊙ distProj μ) (p.2 ⊙ distProj μ)
            (signFilterMat inp)) / Real.log c := EReal.coe_lt_coe_iff.mp hy_lt
        have hgp_pos : 0 < filteredFidelity c (p.1 ⊙ distProj μ) (p.2 ⊙ distProj μ)
            (signFilterMat inp) :=
          lt_of_le_of_ne (filteredFidelity_nonneg (le_of_lt hc) _ _
            (signFilterMat_isGramMatrix inp)) (Ne.symm h0)
        rw [← Real.log_lt_log_iff hgp_pos hthresh_pos, Real.log_exp]
        have hmul := (lt_div_iff₀ hlogc_pos).mp hr_lt
        linarith
    have hev : ∀ᶠ q in 𝓝[S] p,
        filteredFidelity c (q.1 ⊙ distProj μ) (q.2 ⊙ distProj μ) (signFilterMat inp) <
          Real.exp (-(r * Real.log c) / 2) :=
      hg_nhds.eventually (gt_mem_nhds hgp_lt)
    refine hev.mono fun q hq => lt_of_lt_of_le ?_ (le_distDelta2_of_gt_one inp μ q.1 q.2 hc)
    dsimp only
    by_cases h0 : filteredFidelity c (q.1 ⊙ distProj μ) (q.2 ⊙ distProj μ)
        (signFilterMat inp) = 0
    · simp only [h0, ↓reduceIte]; exact EReal.coe_lt_top r
    · simp only [h0, ↓reduceIte, EReal.coe_lt_coe_iff]
      have hq_pos : 0 < filteredFidelity c (q.1 ⊙ distProj μ) (q.2 ⊙ distProj μ)
          (signFilterMat inp) :=
        lt_of_le_of_ne (filteredFidelity_nonneg (le_of_lt hc) _ _
          (signFilterMat_isGramMatrix inp)) (Ne.symm h0)
      have hlog_lt : Real.log (filteredFidelity c (q.1 ⊙ distProj μ) (q.2 ⊙ distProj μ)
          (signFilterMat inp)) < -(r * Real.log c) / 2 := by
        have h := (Real.log_lt_log_iff hq_pos hthresh_pos).mpr hq
        rwa [Real.log_exp] at h
      rw [lt_div_iff₀ hlogc_pos]; linarith
  | top =>
    exact absurd hy not_top_lt

/-- Proposition 8.5 (`prop:avgdelta2-properties`): bundled statement of all six properties of
`distDelta2`. -/
theorem avgdelta2_properties {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom] [Finite ι]
    (inp : Dom → ι → Bool) {μ : Dom → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {A B : Matrix Dom Dom ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    distDelta2 inp μ A B = distDelta2 inp μ B A ∧
    (∀ {a b : ℝ}, 0 < a → 0 < b →
      distDelta2 inp μ ((a : ℂ) • A) ((b : ℂ) • B) =
          distDelta2 inp μ A (((a * b : ℝ) : ℂ) • B) ∧
        distDelta2 inp μ A (((a * b : ℝ) : ℂ) • B) =
          distDelta2 inp μ (((a * b : ℝ) : ℂ) • A) B) ∧
    (∀ {k : ℕ}, 1 ≤ k →
      distDelta2 (prodInp k inp) (prodProbDist k μ) (matTensorPow k A) (matTensorPow k B) =
        (k : EReal) * distDelta2 inp μ A B) ∧
    ((0 : EReal) ≤ distDelta2 inp μ A B ∧
      (distDelta2 inp μ A B = 0 ↔ 1 ≤ rootFidelity (A ⊙ distProj μ) (B ⊙ distProj μ))) ∧
    LowerSemicontinuousOn
      (fun p : Matrix Dom Dom ℂ × Matrix Dom Dom ℂ => distDelta2 inp μ p.1 p.2)
      {p | p.1.PosSemidef ∧ p.2.PosSemidef} :=
  ⟨distDelta2_symm inp hμ hA hB,
   fun ha hb => distDelta2_smul inp hμ hA hB ha hb,
   fun hk => distDelta2_tensorPow inp hμ hA hB hk,
   ⟨distDelta2_nonneg inp μ hA hB, distDelta2_eq_zero_iff inp μ hA hB⟩,
   distDelta2_lowerSemicontinuousOn inp μ⟩

end AvgDelta2Properties

/-! ### Lemma 8.6 (`lem:filtered-delta2-lowerbound`): Lower bounding query complexity -/

section FilteredDelta2LowerBound

/-- Lemma 8.6 (`lem:filtered-delta2-lowerbound`): any `T`-query state-generation algorithm
producing a Gram matrix `Ψ` with `√α ≤ F(Ψ ⊙ |μ⟩⟨μ|, W ⊙ |μ⟩⟨μ|)` satisfies
`distDelta2 inp μ J (α⁻¹ • W) ≤ T`. -/
theorem filtered_delta2_lowerbound {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom]
    [Fintype ι] [DecidableEq ι]
    {inp : Dom → ι → Bool} {μ : Dom → ℝ} (_hμ : IsProbDist μ)
    {W Ψ : Matrix Dom Dom ℂ} (hW : W.PosSemidef) (_hWtr : (W ⊙ distProj μ).trace = 1)
    {α : ℝ} (hα0 : 0 < α) (_hα1 : α ≤ 1)
    (_hΨ : IsGramMatrix Ψ)
    (hF : Real.sqrt α ≤ rootFidelity (Ψ ⊙ distProj μ) (W ⊙ distProj μ))
    {T : ℕ} (hConv : CanConvert inp (allOnes Dom) Ψ T) :
    distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W) ≤ (T : EReal) := by
  obtain ⟨d, alg, hgram⟩ := (canConvert_allOnes_iff inp Ψ T).mp hConv
  change distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W) ≤ ((T : ℝ) : EReal)
  rw [distDelta2_le_coe_iff]
  intro c hc
  have hc_pos : 0 < c := by linarith
  have hc1 : 1 ≤ c := le_of_lt hc
  -- Track d_t = ⟨Γ, Ψ^t ⊙ |μ⟩⟨μ|⟩ for any feasible Γ ≻ 0
  have hprogress : ∀ Γ : Matrix Dom Dom ℂ, Γ.PosDef →
      (∀ i : ι, Γ ⊙ signFilterMat inp i ≤ (c : ℂ) • Γ) →
      hsInnerRe Γ (Ψ ⊙ distProj μ) ≤ c ^ T * hsInnerRe Γ (distProj μ) := by
    intro Γ hΓ hfilt
    have hstep : ∀ t : ℕ, ∀ ht : t ≤ T,
        hsInnerRe Γ (alg.gramMatAt t ht ⊙ distProj μ) ≤
          c ^ t * hsInnerRe Γ (distProj μ) := by
      intro t
      induction t with
      | zero =>
        intro ht
        rw [pow_zero, one_mul, alg.gramMatAt_zero]
        have h1 : allOnes Dom ⊙ distProj μ = distProj μ := by
          ext x y; simp [Matrix.hadamard_apply, allOnes_apply]
        rw [h1]
      | succ t ih =>
        intro ht
        have ht_lt : t < T := ht
        obtain ⟨Z, hZpsd, hZsum, hZdiff⟩ := one_query_decomposition alg t ht_lt
        -- Express Ψ^{t+1} = Z none + ∑ i, signFilterMat inp i ⊙ Z (some i)
        have hnext : alg.gramMatAt (t + 1) ht =
            Z none + ∑ i : ι, signFilterMat inp i ⊙ Z (some i) := by
          have h1 : alg.gramMatAt (t + 1) ht =
              alg.gramMatAt t (Nat.le_of_lt ht_lt) -
                (2 : ℂ) • ∑ i : ι, disagreeMat inp i ⊙ Z (some i) := by
            rw [← hZdiff]; abel
          rw [h1, ← hZsum, Fintype.sum_option, add_sub_assoc]
          congr 1
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [signFilterMat_eq_allOnes_sub]
          ext x y
          simp only [Matrix.sub_apply, Matrix.hadamard_apply, Matrix.smul_apply, allOnes_apply,
            smul_eq_mul]
          ring
        have hμpsd := distProj_posSemidef μ
        have hZμ_psd : ∀ k : Option ι, (Z k ⊙ distProj μ).PosSemidef := fun k =>
          (hZpsd k).hadamard hμpsd
        have hnone_le : hsInnerRe Γ (Z none ⊙ distProj μ) ≤
            c * hsInnerRe Γ (Z none ⊙ distProj μ) := by
          have hnn := hsInnerRe_nonneg_of_posSemidef hΓ.posSemidef (hZμ_psd none)
          nlinarith
        have hsome_le : ∀ i : ι,
            hsInnerRe Γ ((signFilterMat inp i ⊙ Z (some i)) ⊙ distProj μ) ≤
              c * hsInnerRe Γ (Z (some i) ⊙ distProj μ) := fun i => by
          have hshift : hsInnerRe Γ ((signFilterMat inp i ⊙ Z (some i)) ⊙ distProj μ) =
              hsInnerRe (Γ ⊙ signFilterMat inp i) (Z (some i) ⊙ distProj μ) := by
            rw [hsInnerRe_def]; congr 1
            simp only [hsInner_eq_sum, Matrix.hadamard_apply, signFilterMat_apply,
              star_mul']
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            split_ifs <;> simp
          rw [hshift]
          have hle := hsInnerRe_nonneg_of_posSemidef (Matrix.le_iff.mp (hfilt i))
            (hZμ_psd (some i))
          have hsub : hsInnerRe ((c : ℂ) • Γ - Γ ⊙ signFilterMat inp i) (Z (some i) ⊙ distProj μ) =
              c * hsInnerRe Γ (Z (some i) ⊙ distProj μ) -
                hsInnerRe (Γ ⊙ signFilterMat inp i) (Z (some i) ⊙ distProj μ) := by
            simp only [hsInnerRe_def, hsInner_sub_left, hsInner_smul_left, Complex.sub_re,
              Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero]
          linarith
        have hstep_le : hsInnerRe Γ (alg.gramMatAt (t + 1) ht ⊙ distProj μ) ≤
            c * hsInnerRe Γ (alg.gramMatAt t (Nat.le_of_lt ht_lt) ⊙ distProj μ) := by
          have hhad_next : alg.gramMatAt (t + 1) ht ⊙ distProj μ =
              Z none ⊙ distProj μ +
                ∑ i : ι, (signFilterMat inp i ⊙ Z (some i)) ⊙ distProj μ := by
            rw [hnext]; ext x y
            simp only [Matrix.hadamard_apply, Matrix.add_apply, Matrix.sum_apply, add_mul,
              Finset.sum_mul]
          have hhad_cur : alg.gramMatAt t (Nat.le_of_lt ht_lt) ⊙ distProj μ =
              Z none ⊙ distProj μ + ∑ i : ι, Z (some i) ⊙ distProj μ := by
            rw [← hZsum, Fintype.sum_option]; ext x y
            simp only [Matrix.hadamard_apply, Matrix.add_apply, Matrix.sum_apply, add_mul,
              Finset.sum_mul]
          rw [hhad_next, hhad_cur]
          simp only [hsInnerRe_def, hsInner_def, Matrix.trace_add, Complex.add_re,
            Matrix.trace_sum, Complex.re_sum, mul_add, Finset.mul_sum]
          exact add_le_add hnone_le (Finset.sum_le_sum fun i _ => hsome_le i)
        calc hsInnerRe Γ (alg.gramMatAt (t + 1) ht ⊙ distProj μ)
            ≤ c * hsInnerRe Γ (alg.gramMatAt t (Nat.le_of_lt ht_lt) ⊙ distProj μ) := hstep_le
          _ ≤ c * (c ^ t * hsInnerRe Γ (distProj μ)) :=
              mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt ht_lt)) (le_of_lt hc_pos)
          _ = c ^ (t + 1) * hsInnerRe Γ (distProj μ) := by rw [pow_succ']; ring
    have hT := hstep T le_rfl
    rwa [← hgram]
  -- Lower bound c^T * F_c^2(J ⊙ |μ⟩⟨μ|, (α⁻¹ • W) ⊙ |μ⟩⟨μ|) ≥ 1
  have hA1 : allOnes Dom ⊙ distProj μ = distProj μ := by
    ext x y; simp [Matrix.hadamard_apply, allOnes_apply]
  have hW_smul : (((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ = ((α⁻¹ : ℝ) : ℂ) • (W ⊙ distProj μ) := by
    ext x y; simp [Matrix.hadamard_apply, mul_assoc]
  have hF_sq_ge : 1 ≤ c ^ T *
      (filteredFidelity c (allOnes Dom ⊙ distProj μ) ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ)
        (signFilterMat inp)) ^ 2 := by
    have hFc_ge : Real.sqrt (c ^ T)⁻¹ ≤
        filteredFidelity c (allOnes Dom ⊙ distProj μ) ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ)
          (signFilterMat inp) := by
      simp only [filteredFidelity_def]
      refine le_csInf ?_ ?_
      · exact ⟨_, 1, Matrix.PosDef.one, fun i => by
          have h1P : (1 : Matrix Dom Dom ℂ) ⊙ signFilterMat inp i = 1 := by
            ext x y; by_cases hxy : x = y
            · subst hxy; simp [Matrix.hadamard_apply, signFilterMat_apply]
            · simp [Matrix.hadamard_apply, hxy]
          rw [h1P, Matrix.le_iff]
          have hrew : (c : ℂ) • (1 : Matrix Dom Dom ℂ) - 1 =
              ((c - 1 : ℝ) : ℂ) • (1 : Matrix Dom Dom ℂ) := by
            ext x y; by_cases hxy : x = y <;> simp [hxy]
          rw [hrew]; exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by linarith)), rfl⟩
      · rintro _ ⟨Γ, hΓ, hfilt, rfl⟩
        have hΓinv_psd : Γ⁻¹.PosSemidef := hΓ.inv.posSemidef
        have hWμ_psd : (W ⊙ distProj μ).PosSemidef := hW.hadamard (distProj_posSemidef μ)
        have hΨμ_psd' : (Ψ ⊙ distProj μ).PosSemidef := _hΨ.1.hadamard (distProj_posSemidef μ)
        have halb := (rootFidelity_le_alberti hΨμ_psd' hWμ_psd hΓ).1
        have hα_le : α ≤ hsInnerRe Γ (Ψ ⊙ distProj μ) * hsInnerRe Γ⁻¹ (W ⊙ distProj μ) := by
          have h1 := hF.trans halb
          have hsq := sq_le_sq₀ (Real.sqrt_nonneg α) (Real.sqrt_nonneg _) |>.mpr h1
          rwa [Real.sq_sqrt (le_of_lt hα0), Real.sq_sqrt (mul_nonneg
            (hsInnerRe_nonneg_of_posSemidef hΓ.posSemidef hΨμ_psd')
            (hsInnerRe_nonneg_of_posSemidef hΓinv_psd hWμ_psd))] at hsq
        have hprog := hprogress Γ hΓ hfilt
        have hprod_le : α ≤ c ^ T * (hsInnerRe Γ (distProj μ) * hsInnerRe Γ⁻¹ (W ⊙ distProj μ)) :=
          hα_le.trans (by
            have hnn := hsInnerRe_nonneg_of_posSemidef hΓinv_psd hWμ_psd
            nlinarith [mul_le_mul_of_nonneg_right hprog hnn])
        have hsc : hsInnerRe Γ⁻¹ ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ) =
            α⁻¹ * hsInnerRe Γ⁻¹ (W ⊙ distProj μ) := by
          rw [hW_smul]; simp [hsInnerRe_def, hsInner_smul_right]
        rw [hA1, hsc]
        refine Real.sqrt_le_sqrt ?_
        have hct_pos : 0 < c ^ T := pow_pos hc_pos T
        rw [inv_le_iff_one_le_mul₀' hct_pos]
        have hmul : 1 ≤
          c ^ T * (hsInnerRe Γ (distProj μ) * (α⁻¹ * hsInnerRe Γ⁻¹ (W ⊙ distProj μ))) := by
          have h := mul_le_mul_of_nonneg_left hprod_le (le_of_lt (inv_pos.mpr hα0))
          rw [inv_mul_cancel₀ (ne_of_gt hα0)] at h
          linarith
        exact hmul
    have hsq := sq_le_sq₀ (Real.sqrt_nonneg _)
      (filteredFidelity_nonneg hc1 _ _ (signFilterMat_isGramMatrix inp)) |>.mpr hFc_ge
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ c ^ T)
    rwa [mul_inv_cancel₀ (ne_of_gt (pow_pos hc_pos T))] at hmul
  -- Deduce F_c ≠ 0 and -2 log F_c / log c ≤ T
  dsimp only
  have hF_nn := filteredFidelity_nonneg hc1 (allOnes Dom ⊙ distProj μ)
    ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ) (signFilterMat_isGramMatrix inp)
  have hF_ne0 : filteredFidelity c (allOnes Dom ⊙ distProj μ)
      ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ) (signFilterMat inp) ≠ 0 := by
    intro h0; rw [h0] at hF_sq_ge; norm_num at hF_sq_ge
  refine ⟨hF_ne0, ?_⟩
  have hF_pos : 0 < filteredFidelity c (allOnes Dom ⊙ distProj μ)
      ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ) (signFilterMat inp) :=
    lt_of_le_of_ne hF_nn (Ne.symm hF_ne0)
  have hlog_ge : 0 ≤ Real.log (c ^ T * (filteredFidelity c (allOnes Dom ⊙ distProj μ)
      ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ) (signFilterMat inp)) ^ 2) :=
    Real.log_nonneg hF_sq_ge
  rw [Real.log_mul (ne_of_gt (pow_pos hc_pos T)) (ne_of_gt (pow_pos hF_pos 2)),
    Real.log_pow, Real.log_pow] at hlog_ge
  rw [div_le_iff₀ (Real.log_pos hc)]
  push_cast at hlog_ge ⊢
  linarith

end FilteredDelta2LowerBound

/-! ### Lemma 8.7 (`lem:filtered-delta2-upperbound`): Upper bounding query complexity -/

section FilteredDelta2UpperBound

/-- Pure real-arithmetic step showing `√β ≤ (1 - εT) η - √(εT (1 - η))` in Lemma 8.7. -/
private lemma filtered_delta2_fidelity_step {β m L cT1 εT η : ℝ}
    (hsm_lt1 : Real.sqrt m < 1) (hL_gt1 : 1 < L)
    (hL_sub1 : L - 1 = (1 - Real.sqrt m) / (Real.sqrt m - Real.sqrt β))
    (hsm_gt_sb : Real.sqrt β < Real.sqrt m)
    (hcT_ge : 4 * L ^ 2 ≤ cT1) (hεT_nn : 0 ≤ εT)
    (hεT_le : εT ≤ 4 * (1 - Real.sqrt m) / cT1)
    (hη_ge : Real.sqrt m ≤ η) (hη_le1 : η ≤ 1) :
    Real.sqrt β ≤ (1 - εT) * η - Real.sqrt (εT * (1 - η)) := by
  have hL2_gt1 : 1 < L ^ 2 := one_lt_pow₀ hL_gt1 two_ne_zero
  have hcT_gt4 : 4 < cT1 := by linarith
  have hcT_pos : 0 < cT1 := by linarith
  set u : ℝ := Real.sqrt cT1
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hu_gt2 : 2 < u := by
    dsimp only [u]; rw [← hsqrt4]
    exact Real.sqrt_lt_sqrt (by norm_num) hcT_gt4
  have hu_ge_2L : 2 * L ≤ u := by
    dsimp only [u]
    rw [show 2 * L = Real.sqrt (4 * L ^ 2) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith), hsqrt4]]
    exact Real.sqrt_le_sqrt hcT_ge
  have hsq_u : u ^ 2 = cT1 := Real.sq_sqrt (le_of_lt hcT_pos)
  have hεT_u : εT ≤ (1 - Real.sqrt m) * (4 / u ^ 2) := by
    rw [hsq_u]; linarith [show 4 * (1 - Real.sqrt m) / cT1 = (1 - Real.sqrt m) * (4 / cT1) by ring]
  have hsqrt_u : Real.sqrt (εT * (1 - Real.sqrt m)) ≤ (1 - Real.sqrt m) * (2 / u) := by
    have h1 : εT * (1 - Real.sqrt m) ≤ ((1 - Real.sqrt m) * (2 / u)) ^ 2 := by
      have hrew : ((1 - Real.sqrt m) * (2 / u)) ^ 2 =
          (1 - Real.sqrt m) * (4 / u ^ 2) * (1 - Real.sqrt m) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hεT_u (by linarith)
    calc Real.sqrt (εT * (1 - Real.sqrt m))
        ≤ Real.sqrt (((1 - Real.sqrt m) * (2 / u)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (1 - Real.sqrt m) * (2 / u) := Real.sqrt_sq (by positivity)
  have hgeo : 4 / u ^ 2 + 2 / u ≤ 2 / (u - 2) := by
    have hu_pos : 0 < u := by linarith
    have hu2_pos : 0 < u - 2 := by linarith
    rw [div_add_div _ _ (pow_ne_zero 2 (ne_of_gt hu_pos)) (ne_of_gt hu_pos),
      div_le_div_iff₀ (by positivity) hu2_pos]
    nlinarith
  have h2L_le : 2 / (u - 2) ≤ 1 / (L - 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have hη_step : Real.sqrt m - εT - Real.sqrt (εT * (1 - Real.sqrt m)) ≤
      (1 - εT) * η - Real.sqrt (εT * (1 - η)) := by
    have h1 : Real.sqrt (εT * (1 - η)) ≤ Real.sqrt (εT * (1 - Real.sqrt m)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hεT_nn)
    have h2 : Real.sqrt m - εT ≤ (1 - εT) * η := by
      have h4u : 4 / u ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      have hε_le1 : εT ≤ 1 := by nlinarith [Real.sqrt_nonneg m]
      nlinarith
    linarith
  have hcomb : εT + Real.sqrt (εT * (1 - Real.sqrt m)) ≤ (1 - Real.sqrt m) * (1 / (L - 1)) :=
    (add_le_add hεT_u hsqrt_u).trans (by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hgeo.trans h2L_le) (by linarith))
  have hLmul : (1 - Real.sqrt m) * (1 / (L - 1)) = Real.sqrt m - Real.sqrt β := by
    rw [hL_sub1]
    have h1 : 1 - Real.sqrt m ≠ 0 := by linarith
    have h2 : Real.sqrt m - Real.sqrt β ≠ 0 := by linarith
    field_simp
  linarith

/-- Pure real-arithmetic query count bound for `T = ⌈log₂(1 + 4 L²) / log₂ c⌉` in Lemma 8.7. -/
private lemma filtered_delta2_T_bound {α β d c : ℝ} {T : ℕ}
    (hβ0 : 0 < β) (hβα : β < α) (hα1 : α < 1) (hd_pos : 0 < d)
    (hc_gt1 : 1 < c) (hlogc_eq : Real.log c = Real.log (α / ((α + β) / 2)) / d)
    (hcL : c < ((1 - Real.sqrt β) / (Real.sqrt ((α + β) / 2) - Real.sqrt β)) ^ 2)
    (hT_def : T = Nat.ceil
      (Real.logb 2 (1 + 4 * ((1 - Real.sqrt β) / (Real.sqrt ((α + β) / 2) - Real.sqrt β)) ^ 2) /
        Real.logb 2 c)) :
    (T : ℝ) ≤ (10 * α / (α - β)) * Real.logb 2 (2 * (1 - β) / (α - β)) * d := by
  have hα0 : 0 < α := lt_trans hβ0 hβα
  set m : ℝ := (α + β) / 2
  have hm0 : 0 < m := by dsimp only [m]; linarith
  have hm1 : m < 1 := by dsimp only [m]; linarith
  have hsm_gt_sb : Real.sqrt β < Real.sqrt m :=
    Real.sqrt_lt_sqrt (le_of_lt hβ0) (by dsimp only [m]; linarith)
  have hsm_lt1 : Real.sqrt m < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (le_of_lt hm0) hm1
  set L : ℝ := (1 - Real.sqrt β) / (Real.sqrt m - Real.sqrt β)
  have hL_gt1 : 1 < L := by dsimp only [L]; rw [one_lt_div (by linarith)]; linarith
  set R : ℝ := 2 * (1 - β) / (α - β)
  have hR_ge2 : 2 ≤ R := by dsimp only [R]; rw [le_div_iff₀ (by linarith)]; linarith
  have hlogR_ge1 : 1 ≤ Real.logb 2 R := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hR_ge2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogbc_pos : 0 < Real.logb 2 c := Real.logb_pos (by norm_num) hc_gt1
  have hlogbL_pos : 0 < Real.logb 2 (1 + 4 * L ^ 2) :=
    Real.logb_pos (by norm_num) (by nlinarith)
  have hL_le_R : L ≤ R := by
    dsimp only [L, R]
    have hrat : (1 - Real.sqrt β) / (Real.sqrt m - Real.sqrt β) =
        (1 - Real.sqrt β) * (Real.sqrt m + Real.sqrt β) / ((α - β) / 2) := by
      have hden : Real.sqrt m - Real.sqrt β ≠ 0 := by linarith
      have hsq_diff : (Real.sqrt m - Real.sqrt β) * (Real.sqrt m + Real.sqrt β) = (α - β) / 2 := by
        have h1 := Real.sq_sqrt (le_of_lt hm0)
        have h2 := Real.sq_sqrt (le_of_lt hβ0)
        have h3 : m - β = (α - β) / 2 := by dsimp only [m]; ring
        nlinarith
      rw [div_eq_div_iff hden (by linarith), ← hsq_diff]; ring
    rw [hrat, div_le_div_iff₀ (by linarith) (by linarith)]
    have h1 : 1 - β = (1 - Real.sqrt β) * (1 + Real.sqrt β) := by
      nlinarith [Real.sq_sqrt (le_of_lt hβ0)]
    rw [h1]
    have hsb_lt1 : Real.sqrt β < 1 := lt_trans hsm_gt_sb hsm_lt1
    have hprod_nn : 0 ≤ (1 - Real.sqrt β) * (α - β) := mul_nonneg (by linarith) (by linarith)
    have hle' := mul_le_mul_of_nonneg_left
      (show Real.sqrt m + Real.sqrt β ≤ 1 + Real.sqrt β by linarith) hprod_nn
    linarith
  have hT_le_add1 : (T : ℝ) ≤ Real.logb 2 (1 + 4 * L ^ 2) / Real.logb 2 c + 1 := by
    rw [hT_def]; exact le_of_lt (Nat.ceil_lt_add_one (le_of_lt (div_pos hlogbL_pos hlogbc_pos)))
  have hlog_4L2 : Real.logb 2 (1 + 4 * L ^ 2) ≤ 3 + 2 * Real.logb 2 L := by
    have hlt8 : 1 + 4 * L ^ 2 ≤ 8 * L ^ 2 := by nlinarith
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hlt8
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
      show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at hle
    simpa using hle
  have h1_le : 1 ≤ 2 * Real.logb 2 L / Real.logb 2 c := by
    rw [le_div_iff₀ hlogbc_pos, one_mul]
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) (le_of_lt hcL)
    rw [Real.logb_pow] at hle; simpa using hle
  have hlogL_le_R : Real.logb 2 L ≤ Real.logb 2 R :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hL_le_R
  have hT_le_7 : (T : ℝ) ≤ 7 * Real.logb 2 R / Real.logb 2 c := by
    have h1 : Real.logb 2 (1 + 4 * L ^ 2) / Real.logb 2 c + 1 ≤
        (3 + 2 * Real.logb 2 L) / Real.logb 2 c + 2 * Real.logb 2 L / Real.logb 2 c :=
      add_le_add (div_le_div_of_nonneg_right hlog_4L2 (le_of_lt hlogbc_pos)) h1_le
    have h2 : (3 + 2 * Real.logb 2 L) / Real.logb 2 c + 2 * Real.logb 2 L / Real.logb 2 c =
        (3 + 4 * Real.logb 2 L) / Real.logb 2 c := by ring
    have h3 : 3 + 4 * Real.logb 2 L ≤ 7 * Real.logb 2 R := by linarith
    exact hT_le_add1.trans (h1.trans (h2 ▸ div_le_div_of_nonneg_right h3 (le_of_lt hlogbc_pos)))
  have hlogbc_ge : (α - β) / (2 * α * d * Real.log 2) ≤ Real.logb 2 c := by
    rw [Real.logb, hlogc_eq, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsub_pos : 0 < 1 - (α - β) / (2 * α) := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    have hlog_sub := Real.log_le_sub_one_of_pos hsub_pos
    have hm_over_α : 1 - (α - β) / (2 * α) = m / α := by
      dsimp only [m]; have : α ≠ 0 := ne_of_gt hα0; field_simp; ring
    rw [hm_over_α, Real.log_div (ne_of_gt hm0) (ne_of_gt hα0)] at hlog_sub
    have hlog_αm : (α - β) / (2 * α) ≤ Real.log (α / m) := by
      rw [Real.log_div (ne_of_gt hα0) (ne_of_gt hm0)]; linarith
    have hmul := mul_le_mul_of_nonneg_right hlog_αm (by positivity : 0 ≤ 2 * α * d * Real.log 2)
    have hne : 2 * α ≠ 0 := by linarith
    have hsimp : (α - β) / (2 * α) * (2 * α * d * Real.log 2) = (α - β) * (d * Real.log 2) := by
      field_simp
    linarith
  have hT_le_14 : (T : ℝ) ≤ (14 * Real.log 2 * α / (α - β)) * Real.logb 2 R * d := by
    have hinv : 1 / Real.logb 2 c ≤ (2 * α * d * Real.log 2) / (α - β) := by
      rw [div_le_div_iff₀ hlogbc_pos (by linarith)]
      have h := (div_le_iff₀ (by positivity : 0 < 2 * α * d * Real.log 2)).mp hlogbc_ge
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinv (by linarith : 0 ≤ 7 * Real.logb 2 R)
    have hrew1 : 7 * Real.logb 2 R * (1 / Real.logb 2 c) =
        7 * Real.logb 2 R / Real.logb 2 c := by ring
    have hrew2 : 7 * Real.logb 2 R * (2 * α * d * Real.log 2 / (α - β)) =
        (14 * Real.log 2 * α / (α - β)) * Real.logb 2 R * d := by ring
    linarith
  have h14log2 : 14 * Real.log 2 ≤ 10 := by linarith [Real.log_two_lt_d9]
  have hfac_le : 14 * Real.log 2 * α / (α - β) ≤ 10 * α / (α - β) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h14log2 (le_of_lt hα0)) (by linarith)
  exact hT_le_14.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hfac_le (by linarith)) (le_of_lt hd_pos))

/-- Full-support case (`∀ x, 0 < μ x`) of Lemma 8.7 (`lem:filtered-delta2-upperbound`). -/
private lemma filtered_delta2_upperbound_fullSupp {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom]
    [Fintype ι] [DecidableEq ι]
    {inp : Dom → ι → Bool} {μ : Dom → ℝ} (hμ : IsProbDist μ) (hμ_pos : ∀ x, 0 < μ x)
    {W : Matrix Dom Dom ℂ} (hW : W.PosSemidef) (hWtr : (W ⊙ distProj μ).trace = 1)
    {α β : ℝ} (hβ0 : 0 < β) (hβα : β < α) (hα1 : α < 1)
    (hfin : distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W) < ⊤) :
    ∃ (Ψ : Matrix Dom Dom ℂ) (T : ℕ),
      IsGramMatrix Ψ ∧
      Real.sqrt β ≤ rootFidelity (Ψ ⊙ distProj μ) (W ⊙ distProj μ) ∧
      CanConvert inp (allOnes Dom) Ψ T ∧
      (T : ℝ) ≤ (10 * α / (α - β)) * Real.logb 2 (2 * (1 - β) / (α - β)) *
        (distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W)).toReal := by
  have hα0 : 0 < α := lt_trans hβ0 hβα
  have hA1 : allOnes Dom ⊙ distProj μ = distProj μ := by
    ext x y; simp [Matrix.hadamard_apply, allOnes_apply]
  have hW_smul : (((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ = ((α⁻¹ : ℝ) : ℂ) • (W ⊙ distProj μ) := by
    ext x y; simp [Matrix.hadamard_apply, mul_assoc]
  have hWμ_psd : (W ⊙ distProj μ).PosSemidef := hW.hadamard (distProj_posSemidef μ)
  have hWα_psd : (((α⁻¹ : ℝ) : ℂ) • W).PosSemidef :=
    hW.smul (Complex.zero_le_real.mpr (le_of_lt (inv_pos.mpr hα0)))
  have hμ_tr : (distProj μ).trace.re = 1 := by
    simp only [Matrix.trace, Matrix.diag, distProj_apply, Complex.re_sum]
    have h1 : ∑ x : Dom, ((Real.sqrt (μ x) : ℂ) * (Real.sqrt (μ x) : ℂ)).re = ∑ x : Dom, μ x :=
      Finset.sum_congr rfl fun x _ => by
        rw [← Complex.ofReal_mul, Complex.ofReal_re, Real.mul_self_sqrt (hμ.1 x)]
    rw [h1, hμ.2]
  have hWμ_tr : (W ⊙ distProj μ).trace.re = 1 := by rw [hWtr]; simp
  set d : ℝ := (distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W)).toReal
  have hd_eq : distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W) = (d : EReal) :=
    (EReal.coe_toReal (ne_of_lt hfin) (distDelta2_ne_bot _ _ _ _)).symm
  have hd_nn : 0 ≤ d := by
    have h := distDelta2_nonneg inp μ allOnes_posSemidef hWα_psd
    rwa [hd_eq, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h
  -- Factor positivity for the RHS bound
  have hR_ge2 : 2 ≤ 2 * (1 - β) / (α - β) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hlogR_ge1 : 1 ≤ Real.logb 2 (2 * (1 - β) / (α - β)) := by
    conv_lhs => rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hR_ge2
  have hrhs_nn : 0 ≤ (10 * α / (α - β)) * Real.logb 2 (2 * (1 - β) / (α - β)) * d := by
    have h1 : 0 ≤ 10 * α / (α - β) := by positivity
    have h2 : 0 ≤ Real.logb 2 (2 * (1 - β) / (α - β)) := by linarith
    exact mul_nonneg (mul_nonneg h1 h2) hd_nn
  -- Helper: zero-query conversion J → J
  have hConv0 : CanConvert inp (allOnes Dom) (allOnes Dom) 0 := by
    refine (canConvert_allOnes_iff inp (allOnes Dom) 0).mpr
      ⟨0, ⟨fun _ => 1, fun _ => Submonoid.one_mem _⟩, ?_⟩
    ext x y
    simp [QueryAlgorithm.gramMat_def, QueryAlgorithm.gramMatAt_apply, QueryAlgorithm.stateAt_def,
      QueryAlgorithm.execUpTo_def, QueryAlgorithm.execOn_zero, applyMat_one, allOnes_apply,
      inner_self_eq_norm_sq_to_K, QueryAlgorithm.norm_initVec]
  -- Case 1: d = 0
  by_cases hd0 : d = 0
  · have hδ0 : distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W) = 0 := by
      rw [hd_eq, hd0, EReal.coe_zero]
    have hF1 := (distDelta2_eq_zero_iff inp μ allOnes_posSemidef hWα_psd).mp hδ0
    rw [hW_smul] at hF1
    have hFα : Real.sqrt α ≤ rootFidelity (allOnes Dom ⊙ distProj μ) (W ⊙ distProj μ) := by
      have h1 := rootFidelity_smul (allOnes_posSemidef.hadamard (distProj_posSemidef μ)) hWμ_psd
        zero_le_one (le_of_lt (inv_pos.mpr hα0))
      simp only [Complex.ofReal_one, one_smul, one_mul] at h1
      rw [h1] at hF1
      have hmul := mul_le_mul_of_nonneg_left hF1 (Real.sqrt_nonneg α)
      rw [mul_one, ← mul_assoc, ← Real.sqrt_mul (le_of_lt hα0),
        mul_inv_cancel₀ (ne_of_gt hα0), Real.sqrt_one, one_mul] at hmul
      exact hmul
    exact ⟨allOnes Dom, 0, allOnes_isGramMatrix, (Real.sqrt_le_sqrt (le_of_lt hβα)).trans hFα,
      hConv0, by simp [hd0]⟩
  have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
  -- Setup parameters m, L, c
  let m : ℝ := (α + β) / 2
  have hβm : β < m := by dsimp only [m]; linarith
  have hmα : m < α := by dsimp only [m]; linarith
  have hm0 : 0 < m := lt_trans hβ0 hβm
  have hm1 : m < 1 := lt_trans hmα hα1
  have hsm_gt_sb : Real.sqrt β < Real.sqrt m := Real.sqrt_lt_sqrt (le_of_lt hβ0) hβm
  have hsm_lt1 : Real.sqrt m < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (le_of_lt hm0) hm1
  have hsb_lt1 : Real.sqrt β < 1 := lt_trans hsm_gt_sb hsm_lt1
  let L : ℝ := (1 - Real.sqrt β) / (Real.sqrt m - Real.sqrt β)
  have hL_gt1 : 1 < L := by
    dsimp only [L]; rw [one_lt_div (by linarith)]; linarith
  have hL_sub1 : L - 1 = (1 - Real.sqrt m) / (Real.sqrt m - Real.sqrt β) := by
    dsimp only [L]
    have hne : Real.sqrt m - Real.sqrt β ≠ 0 := by linarith
    rw [div_sub_one hne]; ring
  have hL_id : (L * Real.sqrt m - 1) / (L - 1) = Real.sqrt β := by
    rw [hL_sub1]; dsimp only [L]
    have h1 : Real.sqrt m - Real.sqrt β ≠ 0 := by linarith
    have h2 : 1 - Real.sqrt m ≠ 0 := by linarith
    field_simp; ring
  let c : ℝ := (α / m) ^ (1 / d)
  have hαm_gt1 : 1 < α / m := (one_lt_div hm0).mpr hmα
  have hc_gt1 : 1 < c := Real.one_lt_rpow hαm_gt1 (by positivity)
  have hc_pos : 0 < c := lt_trans zero_lt_one hc_gt1
  have hlogc_eq : Real.log c = Real.log (α / m) / d := by
    dsimp only [c]; rw [Real.log_rpow (by positivity)]; ring
  -- Deduce √m ≤ F_c(distProj μ, W ⊙ distProj μ)
  have hFc_ge_sm : Real.sqrt m ≤
      filteredFidelity c (distProj μ) (W ⊙ distProj μ) (signFilterMat inp) := by
    have hc_le := (distDelta2_le_coe_iff inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W) d).mp
      (le_of_eq hd_eq) c hc_gt1
    dsimp only at hc_le
    rw [hA1, hW_smul] at hc_le
    have hsc := filteredFidelity_smul (le_of_lt hc_gt1) (A := distProj μ) (B := W ⊙ distProj μ)
      (signFilterMat_isGramMatrix inp) zero_le_one (le_of_lt (inv_pos.mpr hα0))
    simp only [Complex.ofReal_one, one_smul, one_mul] at hsc
    rw [hsc] at hc_le
    have hF_nn := filteredFidelity_nonneg (le_of_lt hc_gt1) (distProj μ) (W ⊙ distProj μ)
      (signFilterMat_isGramMatrix inp)
    have hF_pos : 0 < filteredFidelity c (distProj μ) (W ⊙ distProj μ) (signFilterMat inp) := by
      refine lt_of_le_of_ne hF_nn fun h0 => hc_le.1 ?_
      rw [← h0, mul_zero]
    have hlog_ge : Real.log (Real.sqrt m) ≤
        Real.log (filteredFidelity c (distProj μ) (W ⊙ distProj μ) (signFilterMat inp)) := by
      have h1 := (div_le_iff₀ (Real.log_pos hc_gt1)).mp hc_le.2
      rw [hlogc_eq, mul_div_cancel₀ _ (ne_of_gt hd_pos),
        Real.log_mul (ne_of_gt (Real.sqrt_pos.mpr (inv_pos.mpr hα0))) (ne_of_gt hF_pos),
        Real.log_sqrt (le_of_lt (inv_pos.mpr hα0)), Real.log_inv,
        Real.log_div (ne_of_gt hα0) (ne_of_gt hm0)] at h1
      rw [Real.log_sqrt (le_of_lt hm0)]
      linarith
    exact (Real.log_le_log_iff (Real.sqrt_pos.mpr hm0) hF_pos).mp hlog_ge
  -- Case 2: L ^ 2 ≤ c ⇒ zero queries suffice via item (ix)
  by_cases hcL : L ^ 2 ≤ c
  · have hsc_ge_L : L ≤ Real.sqrt c := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ L)]
      exact Real.sqrt_le_sqrt hcL
    have hsc_gt1 : 1 < Real.sqrt c := lt_of_lt_of_le hL_gt1 hsc_ge_L
    have hF_ge := rootFidelity_ge_of_filteredFidelity hc_gt1 (distProj_posSemidef μ) hWμ_psd
      (signFilterMat_isGramMatrix inp)
    rw [hμ_tr, hWμ_tr, mul_one, Real.sqrt_one] at hF_ge
    have hstep1 : (Real.sqrt c * Real.sqrt m - 1) / (Real.sqrt c - 1) ≤
        (Real.sqrt c * filteredFidelity c (distProj μ) (W ⊙ distProj μ) (signFilterMat inp) - 1) /
          (Real.sqrt c - 1) :=
      div_le_div_of_nonneg_right (by nlinarith [Real.sqrt_nonneg c]) (by linarith)
    have hstep2 : (L * Real.sqrt m - 1) / (L - 1) ≤
        (Real.sqrt c * Real.sqrt m - 1) / (Real.sqrt c - 1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hFβ : Real.sqrt β ≤ rootFidelity (allOnes Dom ⊙ distProj μ) (W ⊙ distProj μ) := by
      rw [hA1, ← hL_id]; exact (hstep2.trans hstep1).trans hF_ge
    exact ⟨allOnes Dom, 0, allOnes_isGramMatrix, hFβ, hConv0, by simpa using hrhs_nn⟩
  push Not at hcL
  -- Case 3: c < L ^ 2 — construct Ψ via equiv_filtered_fidelity and apply catalyst_state_conversion
  obtain ⟨_, _, C, X, hC_psd, hX_psd, hAC_eq, hFCB_eq⟩ :=
    equiv_filtered_fidelity hc_gt1 (distProj_posSemidef μ) hWμ_psd (signFilterMat_isGramMatrix inp)
  have hmatConj_S : ∀ i : ι, matConj (signFilterMat inp i) = signFilterMat inp i := fun i => by
    ext x y; by_cases h : inp x i = inp y i <;> simp [matConj_apply, signFilterMat_apply, h]
  have hdecomp_C : distProj μ - C =
      ((c - 1 : ℝ) : ℂ) • (∑ i : ι, X i) +
        (2 : ℂ) • ∑ i : ι, disagreeMat inp i ⊙ X i := by
    rw [hAC_eq, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmatConj_S i, signFilterMat_eq_allOnes_sub]
    ext x y
    simp only [Matrix.hadamard_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      allOnes_apply, smul_eq_mul]
    push_cast; ring
  -- Normalize C and X_i by diag(1 / √μ)
  let Dinv : Matrix Dom Dom ℂ := Matrix.diagonal fun x => ((Real.sqrt (μ x))⁻¹ : ℂ)
  have hDinv_herm : Dinvᴴ = Dinv := by
    ext x y
    simp only [Dinv, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, Ne.symm hxy]
  let Chat : Matrix Dom Dom ℂ := Dinv * C * Dinv
  let Xhat : ι → Matrix Dom Dom ℂ := fun i => Dinv * X i * Dinv
  have hChat_psd : Chat.PosSemidef := by
    have h := hC_psd.conjTranspose_mul_mul_same Dinv
    simpa [Chat, hDinv_herm, Matrix.mul_assoc] using h
  have hXhat_psd : ∀ i : ι, (Xhat i).PosSemidef := fun i => by
    have h := (hX_psd i).conjTranspose_mul_mul_same Dinv
    simpa [Xhat, hDinv_herm, Matrix.mul_assoc] using h
  have hChat_had : Chat ⊙ distProj μ = C := by
    ext x y
    simp only [Chat, Dinv, Matrix.hadamard_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      distProj_apply]
    have hx : (Real.sqrt (μ x) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hμ_pos x)))
    have hy : (Real.sqrt (μ y) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hμ_pos y)))
    field_simp
  have hXhat_had : ∀ i : ι, Xhat i ⊙ distProj μ = X i := fun i => by
    ext x y
    simp only [Xhat, Dinv, Matrix.hadamard_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      distProj_apply]
    have hx : (Real.sqrt (μ x) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hμ_pos x)))
    have hy : (Real.sqrt (μ y) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hμ_pos y)))
    field_simp
  have hdecomp_hat : allOnes Dom - Chat =
      ((c - 1 : ℝ) : ℂ) • (∑ i : ι, Xhat i) +
        ∑ i : ι, disagreeMat inp i ⊙ ((2 : ℂ) • Xhat i) := by
    ext x y
    have hxy := congr_fun (congr_fun hdecomp_C x) y
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.hadamard_apply, distProj_apply, smul_eq_mul] at hxy
    have hmul : (Real.sqrt (μ x) : ℂ) * (Real.sqrt (μ y) : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hμ_pos x))))
        (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hμ_pos y))))
    apply mul_right_cancel₀ hmul
    have hCxy : Chat x y * ((Real.sqrt (μ x) : ℂ) * (Real.sqrt (μ y) : ℂ)) = C x y := by
      simpa [Matrix.hadamard_apply, distProj_apply] using congr_fun (congr_fun hChat_had x) y
    have hXxy : ∀ i : ι, Xhat i x y * ((Real.sqrt (μ x) : ℂ) * (Real.sqrt (μ y) : ℂ)) = X i x y :=
      fun i => by
        simpa [Matrix.hadamard_apply, distProj_apply] using congr_fun (congr_fun (hXhat_had i) x) y
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.hadamard_apply, allOnes_apply, smul_eq_mul, sub_mul, add_mul, one_mul,
      Finset.sum_mul]
    rw [hCxy, hxy, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [← hXxy i]; ring
    · refine Finset.sum_congr rfl fun i _ => by rw [← hXxy i]; ring
  -- Define Ψ := Chat + (c - 1) ∑ Xhat_i
  let Ψ : Matrix Dom Dom ℂ := Chat + ((c - 1 : ℝ) : ℂ) • (∑ i : ι, Xhat i)
  have hΨ_decomp : allOnes Dom - Ψ = ∑ i : ι, disagreeMat inp i ⊙ ((2 : ℂ) • Xhat i) := by
    dsimp only [Ψ]; rw [sub_add_eq_sub_sub, hdecomp_hat]; abel
  have hΨ_gram : IsGramMatrix Ψ := by
    refine ⟨hChat_psd.add ((posSemidef_finset_sum' fun i _ => hXhat_psd i).smul
      (Complex.zero_le_real.mpr (by linarith))), fun x => ?_⟩
    have hxx := congr_fun (congr_fun hΨ_decomp x) x
    simp only [Matrix.sub_apply, allOnes_apply, Matrix.sum_apply, Matrix.hadamard_apply,
      disagreeMat_apply, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul,
      Finset.sum_const_zero] at hxx
    exact (sub_eq_zero.mp hxx).symm
  have hΨ_dom : (((c - 1) / 2 : ℝ) : ℂ) • (∑ i : ι, (2 : ℂ) • Xhat i) ≤ Ψ := by
    have hrew : (((c - 1) / 2 : ℝ) : ℂ) • (∑ i : ι, (2 : ℂ) • Xhat i) =
        ((c - 1 : ℝ) : ℂ) • (∑ i : ι, Xhat i) := by
      rw [← Finset.smul_sum, smul_smul]; congr 1; push_cast; ring
    rw [hrew, Matrix.le_iff]
    dsimp only [Ψ]
    simpa [add_sub_cancel_right] using hChat_psd
  have hChat_le_Ψ : Chat ≤ Ψ := by
    rw [Matrix.le_iff]; dsimp only [Ψ]
    rw [add_sub_cancel_left]
    exact (posSemidef_finset_sum' fun i _ => hXhat_psd i).smul
      (Complex.zero_le_real.mpr (by linarith))
  have hη_ge_sm : Real.sqrt m ≤ rootFidelity (Ψ ⊙ distProj μ) (W ⊙ distProj μ) := by
    have hle : C ≤ Ψ ⊙ distProj μ := by
      rw [← hChat_had, Matrix.le_iff]
      have hsub : Ψ ⊙ distProj μ - Chat ⊙ distProj μ = (Ψ - Chat) ⊙ distProj μ := by
        ext x y; simp [Matrix.hadamard_apply, sub_mul]
      rw [hsub]
      exact (Matrix.le_iff.mp hChat_le_Ψ).hadamard (distProj_posSemidef μ)
    calc Real.sqrt m
        ≤ filteredFidelity c (distProj μ) (W ⊙ distProj μ) (signFilterMat inp) := hFc_ge_sm
      _ = rootFidelity C (W ⊙ distProj μ) := hFCB_eq.symm
      _ ≤ rootFidelity (Ψ ⊙ distProj μ) (W ⊙ distProj μ) :=
          rootFidelity_mono hC_psd (hΨ_gram.1.hadamard (distProj_posSemidef μ)) hWμ_psd hWμ_psd
            hle le_rfl
  -- Choose T = ⌈log₂(1 + 4 L²) / log₂ c⌉
  let T : ℕ := Nat.ceil (Real.logb 2 (1 + 4 * L ^ 2) / Real.logb 2 c)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogbc_pos : 0 < Real.logb 2 c := Real.logb_pos (by norm_num) hc_gt1
  have hlogbL_pos : 0 < Real.logb 2 (1 + 4 * L ^ 2) :=
    Real.logb_pos (by norm_num) (by nlinarith)
  have hT_pos : 1 ≤ T := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (div_pos hlogbL_pos hlogbc_pos))
  -- Apply catalyst_state_conversion
  obtain ⟨Ψ', hΨ'_gram, hConv', _, hFid'⟩ := catalyst_state_conversion hμ allOnes_isGramMatrix
    hΨ_gram (fun i => (hXhat_psd i).smul (Complex.zero_le_real.mpr (by norm_num)))
    (le_of_lt hc_gt1) hΨ_decomp hΨ_dom T hT_pos
  have hFid_W := hFid' W hW hWtr
  set s : ℝ := ∑ j ∈ Finset.range T, c ^ j
  set εT : ℝ := (∑ i : ι, ((((2 : ℂ) • Xhat i) ⊙ distProj μ).trace).re) / s
  set η : ℝ := rootFidelity (Ψ ⊙ distProj μ) (W ⊙ distProj μ)
  -- Compute s = (c^T - 1) / (c - 1) and c^T - 1 ≥ 4 L^2
  have hs_eq : s = (c ^ T - 1) / (c - 1) := by
    dsimp only [s]; exact geom_sum_eq (ne_of_gt hc_gt1) T
  have hcT_ge : 4 * L ^ 2 ≤ c ^ T - 1 := by
    have hT_ge : Real.logb 2 (1 + 4 * L ^ 2) / Real.logb 2 c ≤ (T : ℝ) := Nat.le_ceil _
    have hmul : Real.logb 2 (1 + 4 * L ^ 2) ≤ (T : ℝ) * Real.logb 2 c :=
      (div_le_iff₀ hlogbc_pos).mp hT_ge
    have hlog_le : Real.log (1 + 4 * L ^ 2) ≤ Real.log (c ^ T) := by
      rw [Real.log_pow]
      simp only [Real.logb] at hmul
      rw [← mul_div_assoc] at hmul
      exact (div_le_div_iff_of_pos_right hlog2_pos).mp hmul
    have hle : 1 + 4 * L ^ 2 ≤ c ^ T :=
      (Real.log_le_log_iff (by positivity) (pow_pos hc_pos T)).mp hlog_le
    linarith only [hle]
  have hL2_gt1 : 1 < L ^ 2 := one_lt_pow₀ hL_gt1 two_ne_zero
  have hcT_gt4 : 4 < c ^ T - 1 := by linarith only [hcT_ge, hL2_gt1]
  have hcT_pos : 0 < c ^ T - 1 := by linarith only [hcT_gt4]
  -- Bound ∑ i, Tr(X i) = (1 - Tr C) / (c - 1) and εT ≤ 4 (1 - √m) / (c^T - 1)
  have htr_sum : (c - 1) * ∑ i : ι, (X i).trace.re = 1 - C.trace.re := by
    have htr_eq := congrArg (fun M : Matrix Dom Dom ℂ => M.trace.re) hdecomp_C
    have hdiag0 : ((2 : ℂ) • ∑ i : ι, disagreeMat inp i ⊙ X i).trace.re = 0 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.hadamard_apply, disagreeMat_apply, ne_eq, not_true_eq_false,
          ↓reduceIte,
        zero_mul, Finset.sum_const_zero, smul_zero, Complex.zero_re]
    simp only [Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re, hμ_tr,
      hdiag0, add_zero] at htr_eq
    simp only [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum] at htr_eq
    exact htr_eq.symm
  have htrC_ge_m : m ≤ C.trace.re := by
    have halb := (rootFidelity_le_alberti hC_psd hWμ_psd Matrix.PosDef.one).1
    simp only [hsInnerRe_def, hsInner_def, Matrix.conjTranspose_one, inv_one, Matrix.one_mul,
      hWμ_tr, mul_one] at halb
    have h1 : Real.sqrt m ≤ Real.sqrt C.trace.re :=
      hFc_ge_sm.trans (hFCB_eq.symm ▸ halb)
    have htrC_nn : 0 ≤ C.trace.re := by
      simpa [hsInnerRe_def,
        hsInner_def] using hsInnerRe_nonneg_of_posSemidef Matrix.PosSemidef.one hC_psd
    have hsq := (sq_le_sq₀ (Real.sqrt_nonneg m) (Real.sqrt_nonneg C.trace.re)).mpr h1
    rwa [Real.sq_sqrt (le_of_lt hm0), Real.sq_sqrt htrC_nn] at hsq
  have hs_nn : 0 ≤ s := by
    rw [hs_eq]; exact div_nonneg (le_of_lt hcT_pos) (by linarith only [hc_gt1])
  have hεT_nn : 0 ≤ εT := by
    refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) hs_nn
    have hpsd : (((2 : ℂ) • Xhat i) ⊙ distProj μ).PosSemidef :=
      ((hXhat_psd i).smul (show (0 : ℂ) ≤ (2 : ℂ) from
        Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 2))).hadamard (distProj_posSemidef μ)
    simpa [hsInnerRe_def,
      hsInner_def] using hsInnerRe_nonneg_of_posSemidef Matrix.PosSemidef.one hpsd
  have hεT_le : εT ≤ 4 * (1 - Real.sqrt m) / (c ^ T - 1) := by
    have hnum : ∑ i : ι, ((((2 : ℂ) • Xhat i) ⊙ distProj μ).trace).re =
        2 * ∑ i : ι, (X i).trace.re := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : ((2 : ℂ) • Xhat i) ⊙ distProj μ = (2 : ℂ) • X i := by
        rw [← hXhat_had i]; ext x y; simp [Matrix.hadamard_apply, mul_assoc]
      rw [h1, Matrix.trace_smul, smul_eq_mul]; simp
    have hεT_eq : εT = 2 * (1 - C.trace.re) / (c ^ T - 1) := by
      dsimp only [εT]; rw [hnum, hs_eq]
      have hc1_ne : c - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hc_gt1)
      have hcT_ne : c ^ T - 1 ≠ 0 := ne_of_gt hcT_pos
      have hXeq : ∑ i : ι, (X i).trace.re = (1 - C.trace.re) / (c - 1) := by
        rw [eq_div_iff hc1_ne, mul_comm]; exact htr_sum
      rw [hXeq, mul_div_assoc', div_div_div_cancel_right₀ hc1_ne]
    rw [hεT_eq]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hcT_pos)
    have h1m : 1 - m = (1 - Real.sqrt m) * (1 + Real.sqrt m) := by
      nlinarith only [Real.sq_sqrt (le_of_lt hm0)]
    have h1_le_2 : 1 - m ≤ 2 * (1 - Real.sqrt m) := by
      nlinarith only [h1m, hsm_lt1]
    linarith only [htrC_ge_m, h1_le_2]
  -- Deduce √β ≤ rootFidelity (Ψ' ⊙ distProj μ) (W ⊙ distProj μ)
  have hη_le1 : η ≤ 1 := by
    have hΨ_tr : (Ψ ⊙ distProj μ).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.hadamard_apply, distProj_apply]
      have h1 : ∑ x : Dom, Ψ x x * ((Real.sqrt (μ x) : ℂ) * (Real.sqrt (μ x) : ℂ)) =
          ∑ x : Dom, (μ x : ℂ) := Finset.sum_congr rfl fun x _ => by
        rw [hΨ_gram.2 x, one_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (hμ.1 x)]
      rw [h1, ← Complex.ofReal_sum, hμ.2, Complex.ofReal_one]
    exact rootFidelity_le_one ⟨hΨ_gram.1.hadamard (distProj_posSemidef μ), hΨ_tr⟩ ⟨hWμ_psd, hWtr⟩
  have hFid_ge_β : Real.sqrt β ≤ rootFidelity (Ψ' ⊙ distProj μ) (W ⊙ distProj μ) :=
    (filtered_delta2_fidelity_step hsm_lt1 hL_gt1 hL_sub1 hsm_gt_sb hcT_ge hεT_nn hεT_le
      hη_ge_sm hη_le1).trans hFid_W
  have hT_bound : (T : ℝ) ≤ (10 * α / (α - β)) * Real.logb 2 (2 * (1 - β) / (α - β)) * d :=
    filtered_delta2_T_bound hβ0 hβα hα1 hd_pos hc_gt1 hlogc_eq hcL rfl
  exact ⟨Ψ', T, hΨ'_gram, hFid_ge_β, hConv', hT_bound⟩

/-- Lemma 8.7 (`lem:filtered-delta2-upperbound`): for any distribution `μ`, PSD witness `W` with
`Tr(W ⊙ |μ⟩⟨μ|) = 1`, `0 < β < α < 1`, and finite `distDelta2 inp μ J (α⁻¹ • W)`, there exists a
Gram matrix `Ψ` convertible from `J` in `T` queries with
`√β ≤ F(Ψ ⊙ |μ⟩⟨μ|, W ⊙ |μ⟩⟨μ|)` and
`T ≤ (10 α / (α - β)) · log₂(2(1 - β) / (α - β)) · distDelta2(J, α⁻¹ • W)`. -/
theorem filtered_delta2_upperbound {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom]
    [Fintype ι] [DecidableEq ι]
    {inp : Dom → ι → Bool} {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {W : Matrix Dom Dom ℂ} (hW : W.PosSemidef) (hWtr : (W ⊙ distProj μ).trace = 1)
    {α β : ℝ} (hβ0 : 0 < β) (hβα : β < α) (hα1 : α < 1)
    (hfin : distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W) < ⊤) :
    ∃ (Ψ : Matrix Dom Dom ℂ) (T : ℕ),
      IsGramMatrix Ψ ∧
      Real.sqrt β ≤ rootFidelity (Ψ ⊙ distProj μ) (W ⊙ distProj μ) ∧
      CanConvert inp (allOnes Dom) Ψ T ∧
      (T : ℝ) ≤ (10 * α / (α - β)) * Real.logb 2 (2 * (1 - β) / (α - β)) *
        (distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W)).toReal := by
  classical
  let S : Set Dom := {x : Dom | 0 < μ x}
  let μS : S → ℝ := μ ∘ Subtype.val
  have hsum_sub : ∀ {M : Type} [AddCommMonoid M] (g : Dom → M),
      ∑ x : S, g x.1 = ∑ x : Dom, if x ∈ S then g x else 0 := fun g => by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun x _ => x.1)
      (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hμS_pos : ∀ x : S, 0 < μS x := fun x => x.2
  have hμS_prob : IsProbDist μS := by
    refine ⟨fun x => le_of_lt x.2, ?_⟩
    rw [← hμ.2]
    rw [show (∑ x : S, μS x) = ∑ x : S, μ x.1 from rfl, hsum_sub μ]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ S
    · simp [hx]
    · have hx0 : μ x = 0 := le_antisymm (not_lt.mp hx) (hμ.1 x)
      simp [hx, hx0]
  let WS : Matrix S S ℂ := W.submatrix Subtype.val Subtype.val
  have hWS_psd : WS.PosSemidef := hW.submatrix Subtype.val
  have hWS_tr : (WS ⊙ distProj μS).trace = 1 := by
    rw [← hWtr]
    simp only [Matrix.trace, Matrix.diag, Matrix.hadamard_apply, WS, Matrix.submatrix_apply,
      distProj_apply, μS, Function.comp_apply]
    rw [hsum_sub (fun x => W x x * ((Real.sqrt (μ x) : ℂ) * (Real.sqrt (μ x) : ℂ)))]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ S
    · simp [hx]
    · have hx0 : μ x = 0 := le_antisymm (not_lt.mp hx) (hμ.1 x)
      simp [hx, hx0]
  have hα0 : 0 < α := lt_trans hβ0 hβα
  have hWα_psd : (((α⁻¹ : ℝ) : ℂ) • W).PosSemidef :=
    hW.smul (Complex.zero_le_real.mpr (le_of_lt (inv_pos.mpr hα0)))
  have hδ_eq : distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W) =
      distDelta2 (inp ∘ Subtype.val) μS (allOnes S) (((α⁻¹ : ℝ) : ℂ) • WS) := by
    have hsr := distDelta2_support_restriction inp hμ.1 allOnes_posSemidef hWα_psd
    have h1 := hsr.1.trans hsr.2
    have hJ : (allOnes Dom).submatrix (Subtype.val : S → Dom) Subtype.val = allOnes S := by
      ext x y; rfl
    have hWsub : (((α⁻¹ : ℝ) : ℂ) • W).submatrix (Subtype.val : S → Dom) Subtype.val =
        ((α⁻¹ : ℝ) : ℂ) • WS := by ext x y; rfl
    rwa [hJ, hWsub] at h1
  have hfinS : distDelta2 (inp ∘ Subtype.val) μS (allOnes S) (((α⁻¹ : ℝ) : ℂ) • WS) < ⊤ :=
    hδ_eq ▸ hfin
  obtain ⟨ΨS, T, _hΨS_gram, hFS, hConvS, hTS⟩ :=
    filtered_delta2_upperbound_fullSupp hμS_prob hμS_pos hWS_psd hWS_tr hβ0 hβα hα1 hfinS
  obtain ⟨Ψ, hΨ_gram, hConv, hΨ_sub⟩ := canConvert_extend_subtype S hConvS
  have hFid_eq : rootFidelity (Ψ ⊙ distProj μ) (W ⊙ distProj μ) =
      rootFidelity (ΨS ⊙ distProj μS) (WS ⊙ distProj μS) := by
    have h1 : Ψ ⊙ distProj μ = (Ψ ⊙ distProj μ) ⊙ subIndicator S := by
      ext x y; simp only [Matrix.hadamard_apply, subIndicator_apply, distProj_apply
        ]
      by_cases hx : x ∈ S
      · by_cases hy : y ∈ S
        · simp [hx, hy]
        · have hy0 : μ y = 0 := le_antisymm (not_lt.mp hy) (hμ.1 y); simp [hx, hy0]
      · have hx0 : μ x = 0 := le_antisymm (not_lt.mp hx) (hμ.1 x); simp [hx0]
    have h2 : W ⊙ distProj μ = (W ⊙ distProj μ) ⊙ subIndicator S := by
      ext x y; simp only [Matrix.hadamard_apply, subIndicator_apply, distProj_apply
        ]
      by_cases hx : x ∈ S
      · by_cases hy : y ∈ S
        · simp [hx, hy]
        · have hy0 : μ y = 0 := le_antisymm (not_lt.mp hy) (hμ.1 y); simp [hx, hy0]
      · have hx0 : μ x = 0 := le_antisymm (not_lt.mp hx) (hμ.1 x); simp [hx0]
    rw [h1, h2, rootFidelity_hadamard_subIndicator (hΨ_gram.1.hadamard (distProj_posSemidef μ))
      (hW.hadamard (distProj_posSemidef μ)) S]
    have hsub1 : (Ψ ⊙ distProj μ).submatrix (Subtype.val : S → Dom) Subtype.val =
        ΨS ⊙ distProj μS := by rw [← hΨ_sub]; ext x y; rfl
    have hsub2 : (W ⊙ distProj μ).submatrix (Subtype.val : S → Dom) Subtype.val =
        WS ⊙ distProj μS := by ext x y; rfl
    rw [hsub1, hsub2]
  refine ⟨Ψ, T, hΨ_gram, hFid_eq ▸ hFS, hConv, ?_⟩
  rwa [hδ_eq]

end FilteredDelta2UpperBound

end
end Papers.arxiv_2610_06835
