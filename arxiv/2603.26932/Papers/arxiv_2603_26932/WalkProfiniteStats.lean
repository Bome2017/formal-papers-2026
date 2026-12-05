module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, Alexander Van Werde, "On the
   satisfaction frequency of spectral characterization conditions", arXiv:2603.26932v1,
   https://arxiv.org/abs/2603.26932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26932.BoundedDimWalkProbs
public import Papers.arxiv_2603_26932.ProfinitePieceAlgebra
public import Papers.arxiv_2603_26932.ProfiniteProductLimits
public import Papers.arxiv_2603_26932.WalkCharacterization

import Mathlib.Analysis.PSeries
import Papers.arxiv_2603_26932.LocalRingReduction

/-!
# Profinite Symmetric Walk-Matrix Statistics (`arXiv:2603.26932v1`, Section 4.3)

Formalization of Section 4.3 of Nikita Lvov and Alexander Van Werde, *On the satisfaction
frequency of spectral characterization conditions* (`arXiv:2603.26932v1`), under standard Lean
axioms: local piece probability estimates (Lemmas 4.8–4.9), finite-`n` independent-piece
factorizations (`eq:AncientVine`, `eq:NiftyVine`), and the limiting single- and multi-prime
satisfaction probabilities of Condition `\mathcal{W}_p` (Theorem 4.11).

## Source correspondence

* Section 4.3, Lemma 4.8 (`lem: TrivialCoker_pbeta`, `eq:TediousPop`):
  `abs_symMatrixVec_subsingleton_sub_limit_le`.
* Section 4.3, Lemma 4.9 (`lem: 1D-cokernel`, `eq:SafeKee`):
  `abs_symMatrixVec_iso_fq_sub_limit_le`.
* Section 4.3, Theorem 4.11 (`thm: HaarMainWalk`, `eq:AncientVine`, `eq:NiftyVine`, `eq:SlowWisp`,
  `eq:CheekyRock`): `measurableSet_symProfiniteWalkConditionW`,
  `symProfiniteWalkConditionW_prob_eq`, `measurableSet_symProfiniteWalkConditionW_set`,
  `symProfiniteWalkConditionW_set_prob_eq`, `tendsto_symProfiniteWalkConditionW`,
  `tendsto_symProfiniteWalkConditionW_set`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_26932

open Matrix Polynomial MeasureTheory Filter
open scoped ENNReal Topology

/-! ### Part 1: Local piece probability estimates (Lemmas 4.8 and 4.9) -/

section LocalPieceEstimates

variable (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
  (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))

local notation "𝒪" => LocalPieceRingBorel p β hβ hirr
local notation "𝔪" => IsLocalRing.maximalIdeal (LocalPieceRingBorel p β hβ hirr)
local notation "π" => IsLocalRing.residue (LocalPieceRingBorel p β hβ hirr)
local notation "π_mat" => RingHom.mapMatrix (IsLocalRing.residue (LocalPieceRingBorel p β hβ hirr))
local notation "μ" => localPieceHaar p β hβ hirr
local notation "βbar" => Polynomial.map (Int.castRingHom (ZMod p)) β

private lemma localPieceHaar_eq_ringHaar : μ = ringHaar 𝒪 := rfl

private lemma measurableSet_symMatrix_residue_rank (n r : ℕ) :
    MeasurableSet { M : SymMatrix 𝒪 n | (π_mat M.1).rank = r } := by
  have hcl : IsClopen { M : Matrix (Fin n) (Fin n) 𝒪 | (π_mat M).rank = r } :=
    isClopen_of_mod_maximal_pow_matrix p β hβ hirr 1 _ fun A B h ↦ by
      have heq : π_mat A = π_mat B := Matrix.ext fun i j ↦ by
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
        rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
        simpa [pow_one] using h i j
      simp only [Set.mem_ofPred_eq, heq]
  exact hcl.isOpen.measurableSet.preimage measurable_subtype_coe

private lemma measurableSet_symMatrixVec_subsingleton (n : ℕ) :
    MeasurableSet { Mz : SymMatrix 𝒪 n × (Fin n → 𝒪) |
      Subsingleton (matrixVecCoker Mz.1.1 Mz.2) } := by
  let f : SymMatrix 𝒪 n × (Fin n → 𝒪) → Matrix (Fin n) (Fin (n + 1)) 𝒪 :=
    fun Mz ↦ concatCols Mz.1.1 (vecToCol Mz.2)
  have hcont : Continuous (fun Mz : Matrix (Fin n) (Fin n) 𝒪 × (Fin n → 𝒪) ↦
      concatCols Mz.1 (vecToCol Mz.2)) :=
    continuous_matrix fun i j ↦ by
      simp only [concatCols_apply]
      rcases finSumFinEquiv.symm j with j₁ | j₂
      · exact (continuous_apply_apply i j₁).comp continuous_fst
      · exact (continuous_apply i).comp continuous_snd
  change MeasurableSet (f ⁻¹' { X | Subsingleton (matrixCoker X) })
  exact (measurableSet_subsingleton_matrixCoker p β hβ hirr n (n + 1)).preimage
    (hcont.measurable.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))

private lemma measurable_symIdealVec_coe (k : ℕ) :
    Measurable (Prod.map (SymMatrix.map (Subtype.val : ↥𝔪 → 𝒪) :
      SymMatrix ↥𝔪 k → SymMatrix 𝒪 k) (id : (Fin k → 𝒪) → (Fin k → 𝒪))) :=
  (Measurable.subtype_mk (Measurable.of_eval_matrix _ fun i j ↦
    measurable_subtype_coe.comp
      ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_subtype_coe))).prodMap
    measurable_id

private lemma tprod_symOdd_split {q : ℝ} (hq : 2 ≤ q) :
    (∏' i : ℕ, (1 - 1 / q ^ (2 * i + 1))) =
      (1 - 1 / q) * ∏' i : ℕ, (1 - 1 / q ^ (2 * (i + 1) + 1)) := by
  have hr_lt : 1 / q ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  have hsum : Summable (fun i : ℕ ↦ 1 / q ^ (2 * i + 1)) :=
    ((summable_geometric_of_lt_one (by positivity) hr_lt).mul_left (1 / q)).congr fun i ↦ by
      rw [_root_.one_div_pow, one_div_mul_one_div, ← pow_mul, ← pow_succ']
  simpa [Finset.prod_range_one] using tprod_one_sub_eq_prod_range_mul_shift
    (a := fun i ↦ 1 / q ^ (2 * i + 1)) (fun _ ↦ by positivity) hsum 1

private lemma symMatrixVec_rank_sub_limit_le {n k : ℕ} (hk : k ≤ n) :
    |(symMatrixMeasure μ n).real { M : SymMatrix 𝒪 n | (π_mat M.1).rank = n - k } -
        symRankLimitProb (p ^ β.natDegree) k| ≤
      3 / ((p : ℝ) ^ β.natDegree) ^ n := by
  have h := abs_symMatrixMeasure_residue_rank_sub_limit_le
    (isOpen_maximalIdeal_localPieceRingBorel p β hβ hirr) hk
  rw [card_residueField_localPieceRingBorel p β hβ hirr, ← localPieceHaar_eq_ringHaar] at h
  simpa [Nat.cast_pow] using h

private lemma two_le_local_q (hβ' : β.Monic)
    (hirr' : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    (2 : ℝ) ≤ (p : ℝ) ^ β.natDegree := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr (Fact.out : p.Prime).two_le
  exact (pow_one (2 : ℝ)).symm.trans_le ((pow_le_pow_left₀ (by positivity) hp2 1).trans
    (pow_le_pow_right₀ (by linarith) (natDegree_pos_of_monic_irreducible_mod p hβ' hirr')))

private lemma abs_two_term_err_le {r₁ r₂ L₁ L₂ c₁ c₂ E : ℝ}
    (he₁ : |r₁ - L₁| ≤ E) (he₂ : |r₂ - L₂| ≤ E)
    (hc₁0 : 0 ≤ c₁) (hc₁1 : c₁ ≤ 1) (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ ≤ 1) :
    |r₁ * c₁ + r₂ * c₂ - (L₁ * c₁ + L₂ * c₂)| ≤ 2 * E := by
  have hE : 0 ≤ E := le_trans (abs_nonneg _) he₁
  calc |r₁ * c₁ + r₂ * c₂ - (L₁ * c₁ + L₂ * c₂)|
      = |(r₁ - L₁) * c₁ + (r₂ - L₂) * c₂| := by ring_nf
    _ ≤ |(r₁ - L₁) * c₁| + |(r₂ - L₂) * c₂| := abs_add_le _ _
    _ = |r₁ - L₁| * c₁ + |r₂ - L₂| * c₂ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hc₁0, abs_of_nonneg hc₂0]
    _ ≤ E * 1 + E * 1 := by gcongr
    _ = 2 * E := by ring

/-- Lemma 4.8 (`lem: TrivialCoker_pbeta`, `eq:TediousPop`): for every `n ≥ 1`, the probability that
`matrixVecCoker M ζ` is trivial under `(symMatrixMeasure μ n).prod (vecMeasure μ n)` over
`R_{p, β}` lies within `6 / q^n` of `(1 - 1 / q^2) ∏_{i ≥ 1} (1 - 1 / q^{2i + 1})`. -/
theorem abs_symMatrixVec_subsingleton_sub_limit_le {n : ℕ} (hn : 1 ≤ n) :
    |((symMatrixMeasure μ n).prod (vecMeasure μ n)).real
        { Mz | Subsingleton (matrixVecCoker Mz.1.1 Mz.2) } -
      (1 - 1 / ((p : ℝ) ^ β.natDegree) ^ 2) *
        ∏' i : ℕ, (1 - 1 / ((p : ℝ) ^ β.natDegree) ^ (2 * (i + 1) + 1))| ≤
      6 / ((p : ℝ) ^ β.natDegree) ^ n := by
  let ν := (symMatrixMeasure μ n).prod (vecMeasure μ n)
  let S : Set (SymMatrix 𝒪 n × (Fin n → 𝒪)) := { Mz | Subsingleton (matrixVecCoker Mz.1.1 Mz.2) }
  let R₀ : Set (SymMatrix 𝒪 n × (Fin n → 𝒪)) := { Mz | (π_mat Mz.1.1).rank = n - 0 }
  let R₁ : Set (SymMatrix 𝒪 n × (Fin n → 𝒪)) := { Mz | (π_mat Mz.1.1).rank = n - 1 }
  have hS_meas : MeasurableSet S := measurableSet_symMatrixVec_subsingleton p β hβ hirr n
  have hR₁_meas : MeasurableSet R₁ :=
    (measurableSet_symMatrix_residue_rank p β hβ hirr n (n - 1)).preimage measurable_fst
  have hS_eq : S = R₀ ∪ (R₁ ∩ S) := by
    ext ⟨M, z⟩
    simp only [S, R₀, R₁, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Nat.sub_zero,
      subsingleton_matrixCoker_iff_residue_rank]
    have hmap : (concatCols M.1 (vecToCol z)).map π =
        concatCols (π_mat M.1) (vecToCol fun i ↦ π (z i)) := Matrix.ext fun i j ↦ by
      simp only [Matrix.map_apply, concatCols_apply]
      rcases finSumFinEquiv.symm j with j₁ | j₂ <;> rfl
    rw [hmap]
    obtain ⟨hle1, hle2⟩ := rank_concatCols_vecToCol_bounds (π_mat M.1) (fun i ↦ π (z i))
    have hle_n := matrix_rank_le_rows (concatCols (π_mat M.1) (vecToCol fun i ↦ π (z i)))
    have hle_M := matrix_rank_le_rows (π_mat M.1)
    exact ⟨fun hfull ↦ if hM : (π_mat M.1).rank = n then Or.inl hM else Or.inr ⟨by omega, hfull⟩,
      by rintro (hM | ⟨_, hfull⟩) <;> omega⟩
  have hR₀_val : ν.real R₀ =
      (symMatrixMeasure μ n).real { M : SymMatrix 𝒪 n | (π_mat M.1).rank = n - 0 } := by
    rw [show R₀ = { M : SymMatrix 𝒪 n | (π_mat M.1).rank = n - 0 } ×ˢ Set.univ by
      ext ⟨M, z⟩; simp [R₀], Measure.real, Measure.prod_prod, measure_univ, mul_one,
      ← Measure.real_def]
  have hSk : MeasurableSet { Kz : SymMatrix ↥𝔪 1 × (Fin 1 → 𝒪) |
      Subsingleton (matrixVecCoker (Kz.1.map Subtype.val).1 Kz.2) } := by
    change MeasurableSet (Prod.map (SymMatrix.map (Subtype.val : ↥𝔪 → 𝒪)) id ⁻¹'
      { Mz : SymMatrix 𝒪 1 × (Fin 1 → 𝒪) | Subsingleton (matrixVecCoker Mz.1.1 Mz.2) })
    exact (measurableSet_symMatrixVec_subsingleton p β hβ hirr 1).preimage
      (measurable_symIdealVec_coe p β hβ hirr 1)
  set q : ℝ := (p : ℝ) ^ β.natDegree
  have hq2 : 2 ≤ q := two_le_local_q p β hβ hirr
  have hq_pos : 0 < q := by linarith
  have hR₁S_val : ν.real (R₁ ∩ S) =
      (symMatrixMeasure μ n).real { M : SymMatrix 𝒪 n | (π_mat M.1).rank = n - 1 } *
        (1 - 1 / q) := by
    have hred := symMatrixVecMeasure_localPieceHaar_residue_rank_inter_coker_eq p β hβ hirr
      (n := n) (k := 1) hn (E := fun A z ↦ Subsingleton (matrixVecCoker A z))
      (fun _ _ _ _ ⟨e⟩ ↦ e.toEquiv.subsingleton_congr) hS_meas hSk
    rw [Measure.real, hred, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]
    exact congr_arg _ (symMatrixVec_one_subsingleton_prob p β hβ hirr)
  have hprob : ν.real S =
      (symMatrixMeasure μ n).real { M : SymMatrix 𝒪 n | (π_mat M.1).rank = n - 0 } * 1 +
      (symMatrixMeasure μ n).real { M : SymMatrix 𝒪 n | (π_mat M.1).rank = n - 1 } *
        (1 - 1 / q) := by
    have hdisj : Disjoint R₀ (R₁ ∩ S) := Set.disjoint_left.mpr fun _ h0 ⟨h1, _⟩ ↦ by
      simp only [R₀, R₁, Set.mem_ofPred_eq] at h0 h1; omega
    rw [hS_eq, measureReal_union hdisj (hR₁_meas.inter hS_meas), hR₀_val, hR₁S_val, mul_one]
  have hlim_eq :
      symRankLimitProb (p ^ β.natDegree) 0 * 1 +
        symRankLimitProb (p ^ β.natDegree) 1 * (1 - 1 / q) =
      (1 - 1 / q ^ 2) * ∏' i : ℕ, (1 - 1 / q ^ (2 * (i + 1) + 1)) := by
    rw [symRankLimitProb_def, symRankLimitProb_def]
    simp only [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.prod_empty, one_mul, mul_one,
      Finset.Icc_self, Finset.prod_singleton, pow_one, Nat.cast_pow]
    change (∏' i : ℕ, (1 - 1 / q ^ (2 * i + 1))) +
        (q - 1)⁻¹ * (∏' i : ℕ, (1 - 1 / q ^ (2 * i + 1))) * (1 - 1 / q) = _
    rw [tprod_symOdd_split hq2]
    have halg : (1 - 1 / q) + (q - 1)⁻¹ * (1 - 1 / q) * (1 - 1 / q) = 1 - 1 / q ^ 2 := by
      field_simp [show q ≠ 0 by linarith, show q - 1 ≠ 0 by linarith]; ring
    rw [← halg]; ring
  change |ν.real S - (1 - 1 / q ^ 2) * ∏' i : ℕ, (1 - 1 / q ^ (2 * (i + 1) + 1))| ≤ 6 / q ^ n
  rw [hprob, ← hlim_eq]
  exact (abs_two_term_err_le (c₁ := 1) (c₂ := 1 - 1 / q)
    (symMatrixVec_rank_sub_limit_le p β hβ hirr (k := 0) (Nat.zero_le n))
    (symMatrixVec_rank_sub_limit_le p β hβ hirr (k := 1) hn)
    zero_le_one le_rfl (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) hq_pos.le))
    (sub_le_self 1 (by positivity))).trans_eq (by dsimp only [q]; ring)

/-- Lemma 4.9 (`lem: 1D-cokernel`, `eq:SafeKee`): for every `n ≥ 2`, the probability that
`matrixVecCoker M ζ ≃ₗ[ℤ[X]] 𝔽_p[X] / (β mod p)` under `(symMatrixMeasure μ n).prod
(vecMeasure μ n)` over `R_{p, β}` lies within `6 / q^n` of
`(1 / q^2) (1 - 1 / q^2)^2 ∏_{i ≥ 1} (1 - 1 / q^{2i + 1})`. -/
theorem abs_symMatrixVec_iso_fq_sub_limit_le {n : ℕ} (hn : 2 ≤ n) :
    |((symMatrixMeasure μ n).prod (vecMeasure μ n)).real
        { Mz | Nonempty (matrixVecCoker Mz.1.1 Mz.2 ≃ₗ[Polynomial ℤ]
          (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) } -
      (1 / ((p : ℝ) ^ β.natDegree) ^ 2) * (1 - 1 / ((p : ℝ) ^ β.natDegree) ^ 2) ^ 2 *
        ∏' i : ℕ, (1 - 1 / ((p : ℝ) ^ β.natDegree) ^ (2 * (i + 1) + 1))| ≤
      6 / ((p : ℝ) ^ β.natDegree) ^ n := by
  let ν := (symMatrixMeasure μ n).prod (vecMeasure μ n)
  let T : Set (SymMatrix 𝒪 n × (Fin n → 𝒪)) :=
    { Mz | Nonempty (matrixVecCoker Mz.1.1 Mz.2 ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) }
  let R₁ : Set (SymMatrix 𝒪 n × (Fin n → 𝒪)) := { Mz | (π_mat Mz.1.1).rank = n - 1 }
  let R₂ : Set (SymMatrix 𝒪 n × (Fin n → 𝒪)) := { Mz | (π_mat Mz.1.1).rank = n - 2 }
  have hT_meas : MeasurableSet T := measurableSet_symMatrixVecCoker_iso_fq p β hβ hirr n
  have hR₂_meas : MeasurableSet R₂ :=
    (measurableSet_symMatrix_residue_rank p β hβ hirr n (n - 2)).preimage measurable_fst
  have hT_eq : T = (R₁ ∩ T) ∪ (R₂ ∩ T) := by
    ext ⟨M, z⟩; simp only [T, R₁, R₂, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
    exact ⟨fun h ↦ (residue_rank_of_matrixVecCoker_iso_fq p β hβ hirr hn M.1 z h).imp
      (fun h1 ↦ ⟨h1, h⟩) (fun h2 ↦ ⟨h2, h⟩), by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h⟩
  have hE_inv : ∀ {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) 𝒪) (z₁ : Fin m₁ → 𝒪)
      (B : Matrix (Fin m₂) (Fin m₂) 𝒪) (z₂ : Fin m₂ → 𝒪),
      Nonempty (matrixVecCoker A z₁ ≃ₗ[𝒪] matrixVecCoker B z₂) →
      (Nonempty (matrixVecCoker A z₁ ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) ↔
        Nonempty (matrixVecCoker B z₂ ≃ₗ[Polynomial ℤ]
          (Polynomial (ZMod p) ⧸ Ideal.span {βbar}))) := fun _ _ _ _ ⟨e⟩ ↦
    ⟨fun ⟨f⟩ ↦ ⟨(e.restrictScalars (Polynomial ℤ)).symm.trans f⟩,
     fun ⟨f⟩ ↦ ⟨(e.restrictScalars (Polynomial ℤ)).trans f⟩⟩
  have hSk : ∀ k : ℕ, MeasurableSet { Kz : SymMatrix ↥𝔪 k × (Fin k → 𝒪) |
      Nonempty (matrixVecCoker (Kz.1.map Subtype.val).1 Kz.2 ≃ₗ[Polynomial ℤ]
        (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) } := fun k ↦ by
    change MeasurableSet (Prod.map (SymMatrix.map (Subtype.val : ↥𝔪 → 𝒪)) id ⁻¹'
      { Mz : SymMatrix 𝒪 k × (Fin k → 𝒪) | Nonempty (matrixVecCoker Mz.1.1 Mz.2 ≃ₗ[Polynomial ℤ]
        (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) })
    exact (measurableSet_symMatrixVecCoker_iso_fq p β hβ hirr k).preimage
      (measurable_symIdealVec_coe p β hβ hirr k)
  set q : ℝ := (p : ℝ) ^ β.natDegree
  set c₁ : ℝ := (1 / q) * (1 - 1 / q ^ 2) * (1 - 1 / q)
  set c₂ : ℝ := (1 - 1 / q ^ 2) ^ 2 * (1 - 1 / q)
  have hR₁T_val : ν.real (R₁ ∩ T) =
      (symMatrixMeasure μ n).real { M : SymMatrix 𝒪 n | (π_mat M.1).rank = n - 1 } * c₁ := by
    have hred := symMatrixVecMeasure_localPieceHaar_residue_rank_inter_coker_eq p β hβ hirr
      (n := n) (k := 1) (by omega) hE_inv hT_meas (hSk 1)
    rw [Measure.real, hred, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]
    exact congr_arg _ (symMatrixVec_one_iso_fq_prob p β hβ hirr)
  have hR₂T_val : ν.real (R₂ ∩ T) =
      (symMatrixMeasure μ n).real { M : SymMatrix 𝒪 n | (π_mat M.1).rank = n - 2 } * c₂ := by
    have hred := symMatrixVecMeasure_localPieceHaar_residue_rank_inter_coker_eq p β hβ hirr
      (n := n) (k := 2) hn hE_inv hT_meas (hSk 2)
    rw [Measure.real, hred, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]
    exact congr_arg _ (symMatrixVec_two_iso_fq_prob p β hβ hirr)
  have hprob : ν.real T =
      (symMatrixMeasure μ n).real { M : SymMatrix 𝒪 n | (π_mat M.1).rank = n - 1 } * c₁ +
      (symMatrixMeasure μ n).real { M : SymMatrix 𝒪 n | (π_mat M.1).rank = n - 2 } * c₂ := by
    have hdisj : Disjoint (R₁ ∩ T) (R₂ ∩ T) := Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨h2, _⟩ ↦ by
      simp only [R₁, R₂, Set.mem_ofPred_eq] at h1 h2; omega
    rw [hT_eq, measureReal_union hdisj (hR₂_meas.inter hT_meas), hR₁T_val, hR₂T_val]
  have hq2 : 2 ≤ q := two_le_local_q p β hβ hirr
  have hq_pos : 0 < q := by linarith
  have hlim_eq :
      symRankLimitProb (p ^ β.natDegree) 1 * c₁ + symRankLimitProb (p ^ β.natDegree) 2 * c₂ =
      (1 / q ^ 2) * (1 - 1 / q ^ 2) ^ 2 * ∏' i : ℕ, (1 - 1 / q ^ (2 * (i + 1) + 1)) := by
    have hIcc2 : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
    rw [symRankLimitProb_def, symRankLimitProb_def]
    simp only [Finset.Icc_self, Finset.prod_singleton, pow_one, hIcc2,
      Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), Nat.cast_pow]
    change (q - 1)⁻¹ * (∏' i : ℕ, (1 - 1 / q ^ (2 * i + 1))) * c₁ +
        ((q - 1)⁻¹ * (q ^ 2 - 1)⁻¹) * (∏' i : ℕ, (1 - 1 / q ^ (2 * i + 1))) * c₂ = _
    rw [tprod_symOdd_split hq2]
    have halg : ((q - 1)⁻¹ * c₁ + (q - 1)⁻¹ * (q ^ 2 - 1)⁻¹ * c₂) * (1 - 1 / q) =
        (1 / q ^ 2) * (1 - 1 / q ^ 2) ^ 2 := by
      simp only [c₁, c₂]
      field_simp [show q ≠ 0 by linarith, show q - 1 ≠ 0 by linarith,
        show q ^ 2 - 1 ≠ 0 by nlinarith]; ring
    rw [← halg]; ring
  change |ν.real T - (1 / q ^ 2) * (1 - 1 / q ^ 2) ^ 2 *
    ∏' i : ℕ, (1 - 1 / q ^ (2 * (i + 1) + 1))| ≤ 6 / q ^ n
  rw [hprob, ← hlim_eq]
  have hinv_le : 1 / q ≤ 1 := div_le_one_of_le₀ (by linarith) hq_pos.le
  have h1q_0 : 0 ≤ 1 - 1 / q := sub_nonneg.mpr hinv_le
  have h1q_1 : 1 - 1 / q ≤ 1 := sub_le_self 1 (by positivity)
  have h1q2_0 : 0 ≤ 1 - 1 / q ^ 2 :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by nlinarith) (by positivity))
  have h1q2_1 : 1 - 1 / q ^ 2 ≤ 1 := sub_le_self 1 (by positivity)
  exact (abs_two_term_err_le (c₁ := c₁) (c₂ := c₂)
    (symMatrixVec_rank_sub_limit_le p β hβ hirr (k := 1) (by omega))
    (symMatrixVec_rank_sub_limit_le p β hβ hirr (k := 2) hn)
    (by dsimp only [c₁]; positivity)
    (by dsimp only [c₁]; exact (mul_le_mul (mul_le_mul hinv_le h1q2_1 h1q2_0 zero_le_one)
      h1q_1 h1q_0 (by positivity)).trans_eq (by ring))
    (by dsimp only [c₂]; positivity)
    (by dsimp only [c₂]; exact (mul_le_mul (pow_le_one₀ h1q2_0 h1q2_1)
      h1q_1 h1q_0 zero_le_one).trans_eq (by ring))).trans_eq (by dsimp only [q]; ring)

end LocalPieceEstimates

/-! ### Part 2: Finite-`n` profinite factorizations (`eq:AncientVine`, `eq:NiftyVine`) -/

section ProfiniteFactorization

local notation "R̂" => ProfiniteRingCompletion (Polynomial ℤ)

private noncomputable def profiniteSymVecPiMap (n : ℕ) (Mz : SymMatrix R̂ n × (Fin n → R̂))
    (idx : PrimeIrredIdx) :
    SymMatrix (LocalPieceRingBorelAt idx) n × (Fin n → LocalPieceRingBorelAt idx) :=
  (symMatrixPiMap profinitePolyBorelAlgEquiv Mz.1 idx,
    fun r : Fin n ↦ profinitePolyBorelAlgEquiv (Mz.2 r) idx)

private lemma measurable_profiniteSymVecPiMap (n : ℕ) :
    Measurable (profiniteSymVecPiMap n) :=
  Measurable.of_eval fun idx ↦
    (Measurable.subtype_mk (Measurable.of_eval_matrix _ fun i j ↦
      ((measurable_pi_apply idx).comp continuous_profinitePolyBorelAlgEquiv.measurable).comp
        ((Matrix.measurable_apply (i := i) (j := j)).comp
          (measurable_subtype_coe.comp measurable_fst)))).prodMk
    (Measurable.of_eval fun r ↦
      ((measurable_pi_apply idx).comp continuous_profinitePolyBorelAlgEquiv.measurable).comp
        ((measurable_pi_apply r).comp measurable_snd))

private noncomputable def localPieceSymVecMeasure (n : ℕ) (idx : PrimeIrredIdx) :
    Measure (SymMatrix (LocalPieceRingBorelAt idx) n × (Fin n → LocalPieceRingBorelAt idx)) :=
  let _ : Fact idx.1.1.Prime := ⟨idx.1.2⟩
  (symMatrixMeasure (localPieceHaar idx.1.1 (liftMonicPoly idx.2.1) (monic_liftMonicPoly idx.2.1)
      (irreducible_map_liftMonicPoly idx.2)) n).prod
    (vecMeasure (localPieceHaar idx.1.1 (liftMonicPoly idx.2.1) (monic_liftMonicPoly idx.2.1)
      (irreducible_map_liftMonicPoly idx.2)) n)

private lemma isProbabilityMeasure_localPieceSymVecMeasure (n : ℕ) (idx : PrimeIrredIdx) :
    IsProbabilityMeasure (localPieceSymVecMeasure n idx) := by
  let _ : Fact idx.1.1.Prime := ⟨idx.1.2⟩
  exact inferInstanceAs (IsProbabilityMeasure ((symMatrixMeasure (localPieceHaar idx.1.1
    (liftMonicPoly idx.2.1) (monic_liftMonicPoly idx.2.1)
    (irreducible_map_liftMonicPoly idx.2)) n).prod _))

private lemma map_profiniteSymVecPiMap_eq_infinitePi (n : ℕ) :
    ((symMatrixMeasure (profiniteHaar (Polynomial ℤ)) n).prod
        (vecMeasure (profiniteHaar (Polynomial ℤ)) n)).map (profiniteSymVecPiMap n) =
      Measure.infinitePi (localPieceSymVecMeasure n) := by
  let μAt : ∀ idx : PrimeIrredIdx, Measure (LocalPieceRingBorelAt idx) := fun idx ↦
    let _ : Fact idx.1.1.Prime := ⟨idx.1.2⟩
    localPieceHaar idx.1.1 (liftMonicPoly idx.2.1) (monic_liftMonicPoly idx.2.1)
      (irreducible_map_liftMonicPoly idx.2)
  let _ : ∀ idx : PrimeIrredIdx, IsProbabilityMeasure (μAt idx) := fun idx ↦ by
    let _ : Fact idx.1.1.Prime := ⟨idx.1.2⟩; exact inferInstance
  exact map_symMatrixVecPiMap_eq_infinitePi (profiniteHaar (Polynomial ℤ)) μAt
    continuous_profinitePolyBorelAlgEquiv.measurable map_profiniteHaar_poly_eq_infinitePi n

private noncomputable def profiniteModulePiece_matrixVecCoker_equiv_idx {n : ℕ}
    (p : Nat.Primes) (β : Polynomial ℤ) (hβ : β.Monic)
    (hirr : let _ : Fact p.1.Prime := ⟨p.2⟩; Irreducible (β.map (Int.castRingHom (ZMod p.1))))
    (Mz : SymMatrix R̂ n × (Fin n → R̂)) :
    let _ : Fact p.1.Prime := ⟨p.2⟩
    profiniteModulePiece p.1 β hβ (matrixVecCoker Mz.1.1 Mz.2) ≃ₗ[Polynomial ℤ]
      matrixVecCoker
        (profiniteSymVecPiMap n Mz ⟨p, ⟨β.map (Int.castRingHom (ZMod p.1)), hβ.map _, hirr⟩⟩).1.1
        (profiniteSymVecPiMap n Mz
          ⟨p, ⟨β.map (Int.castRingHom (ZMod p.1)), hβ.map _, hirr⟩⟩).2 := by
  let _ : Fact p.1.Prime := ⟨p.2⟩
  let βbar : MonicIrredPoly (ZMod p.1) := ⟨β.map (Int.castRingHom (ZMod p.1)), hβ.map _, hirr⟩
  let idx : PrimeIrredIdx := ⟨p, βbar⟩
  let e₁ := profiniteModulePieceCongr p.1 hβ (monic_liftMonicPoly βbar.1)
    (map_liftMonicPoly βbar.1 βbar.2.1).symm (matrixVecCoker Mz.1.1 Mz.2)
  let e₂ := profiniteModulePieceMatrixVecCokerPolyEquiv p.1 (liftMonicPoly βbar.1)
    (monic_liftMonicPoly βbar.1) Mz.1.1 Mz.2
  have hfun : ∀ r : R̂, profinitePolyToLocalPieceRing p.1 (liftMonicPoly βbar.1)
      (monic_liftMonicPoly βbar.1) r = profinitePolyBorelAlgEquiv r idx := fun r ↦ by
    rw [profinitePolyBorelAlgEquiv_apply]; exact profinitePolyToLocalPieceRing_liftMonicPoly idx r
  have hM_eq : Mz.1.1.map (profinitePolyToLocalPieceRing p.1 (liftMonicPoly βbar.1)
      (monic_liftMonicPoly βbar.1)) = (profiniteSymVecPiMap n Mz idx).1.1 :=
    Matrix.ext fun i j ↦ hfun (Mz.1.1 i j)
  have hζ_eq : (fun r ↦ profinitePolyToLocalPieceRing p.1 (liftMonicPoly βbar.1)
      (monic_liftMonicPoly βbar.1) (Mz.2 r)) = (profiniteSymVecPiMap n Mz idx).2 :=
    funext fun r ↦ hfun (Mz.2 r)
  change profiniteModulePiece p.1 β hβ (matrixVecCoker Mz.1.1 Mz.2) ≃ₗ[Polynomial ℤ]
    matrixVecCoker (profiniteSymVecPiMap n Mz idx).1.1 (profiniteSymVecPiMap n Mz idx).2
  rw [← hM_eq, ← hζ_eq]; exact e₁.trans e₂

private def walkFiberEvent (p : Nat.Primes) (n : ℕ) :
    Set (∀ β : MonicIrredPoly (ZMod p.1),
      SymMatrix (LocalPieceRingBorelAt ⟨p, β⟩) n × (Fin n → LocalPieceRingBorelAt ⟨p, β⟩)) :=
  let _ : Fact p.1.Prime := ⟨p.2⟩
  { ω | (∀ β : MonicIrredPoly (ZMod p.1), Subsingleton (matrixVecCoker (ω β).1.1 (ω β).2)) ∨
    ∃ a : ZMod p.1,
      Nonempty (matrixVecCoker (ω (linearMonicIrredPoly a)).1.1 (ω (linearMonicIrredPoly a)).2
        ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p.1) ⧸ Ideal.span {Polynomial.X - Polynomial.C a})) ∧
      ∀ β : MonicIrredPoly (ZMod p.1), β ≠ linearMonicIrredPoly a →
        Subsingleton (matrixVecCoker (ω β).1.1 (ω β).2) }

private lemma profiniteConditionW_iff_mem_walkFiberEvent {n : ℕ} (p : Nat.Primes)
    (Mz : SymMatrix R̂ n × (Fin n → R̂)) :
    let _ : Fact p.1.Prime := ⟨p.2⟩
    ProfiniteConditionW p.1 (matrixVecCoker Mz.1.1 Mz.2) ↔
      (fun β : MonicIrredPoly (ZMod p.1) ↦ profiniteSymVecPiMap n Mz ⟨p, β⟩) ∈
        walkFiberEvent p n := by
  let _ : Fact p.1.Prime := ⟨p.2⟩
  have heqv := fun (β : Polynomial ℤ) (hβ : β.Monic)
      (hirr : Irreducible (β.map (Int.castRingHom (ZMod p.1)))) ↦
    profiniteModulePiece_matrixVecCoker_equiv_idx p β hβ hirr Mz
  have htrans : ∀ β₁ β₂ : MonicIrredPoly (ZMod p.1), β₁ = β₂ →
      (matrixVecCoker (profiniteSymVecPiMap n Mz ⟨p, β₁⟩).1.1
          (profiniteSymVecPiMap n Mz ⟨p, β₁⟩).2 ≃ₗ[Polynomial ℤ]
        matrixVecCoker (profiniteSymVecPiMap n Mz ⟨p, β₂⟩).1.1
          (profiniteSymVecPiMap n Mz ⟨p, β₂⟩).2) := by
    rintro _ _ rfl; exact LinearEquiv.refl _ _
  have hlift_eqv : ∀ β : MonicIrredPoly (ZMod p.1),
      profiniteModulePiece p.1 (liftMonicPoly β.1) (monic_liftMonicPoly β.1)
          (matrixVecCoker Mz.1.1 Mz.2) ≃ₗ[Polynomial ℤ]
        matrixVecCoker (profiniteSymVecPiMap n Mz ⟨p, β⟩).1.1
          (profiniteSymVecPiMap n Mz ⟨p, β⟩).2 := fun β ↦
    (heqv (liftMonicPoly β.1) (monic_liftMonicPoly β.1) (irreducible_map_liftMonicPoly β)).trans
      (htrans _ _ (Subtype.ext (map_liftMonicPoly β.1 β.2.1)))
  have hlin_eqv : ∀ a : ℤ,
      profiniteModulePiece p.1 (Polynomial.X - Polynomial.C a) (Polynomial.monic_X_sub_C a)
          (matrixVecCoker Mz.1.1 Mz.2) ≃ₗ[Polynomial ℤ]
        matrixVecCoker (profiniteSymVecPiMap n Mz ⟨p, linearMonicIrredPoly (a : ZMod p.1)⟩).1.1
          (profiniteSymVecPiMap n Mz ⟨p, linearMonicIrredPoly (a : ZMod p.1)⟩).2 := fun a ↦
    (heqv (Polynomial.X - Polynomial.C a) (Polynomial.monic_X_sub_C a)
      (by simpa using Polynomial.irreducible_X_sub_C (a : ZMod p.1))).trans
      (htrans _ _ (Subtype.ext (by simp)))
  refine or_congr ⟨fun h β ↦ ?_, fun h β hβ hirr ↦ ?_⟩ ⟨?_, ?_⟩
  · exact (hlift_eqv β).toEquiv.subsingleton_congr.mp
      (h (liftMonicPoly β.1) (monic_liftMonicPoly β.1) (irreducible_map_liftMonicPoly β))
  · exact (heqv β hβ hirr).toEquiv.subsingleton_congr.mpr
      (h ⟨β.map (Int.castRingHom (ZMod p.1)), hβ.map _, hirr⟩)
  · rintro ⟨a, ⟨e_a⟩, hall⟩
    refine ⟨(a : ZMod p.1), ⟨(hlin_eqv a).symm.trans e_a⟩, fun β hne ↦ ?_⟩
    have hmap_ne : (liftMonicPoly β.1).map (Int.castRingHom (ZMod p.1)) ≠
        Polynomial.X - Polynomial.C (a : ZMod p.1) := by
      rw [map_liftMonicPoly β.1 β.2.1]; exact fun heq ↦ hne (Subtype.ext heq)
    exact (hlift_eqv β).toEquiv.subsingleton_congr.mp
      (hall (liftMonicPoly β.1) (monic_liftMonicPoly β.1)
        (irreducible_map_liftMonicPoly β) hmap_ne)
  · rintro ⟨a, ⟨e_a⟩, hall⟩
    obtain ⟨a₀, rfl⟩ := ZMod.intCast_surjective a
    exact ⟨a₀, ⟨(hlin_eqv a₀).trans e_a⟩, fun β hβ hirr hne ↦
      (heqv β hβ hirr).toEquiv.subsingleton_congr.mpr
        (hall ⟨β.map (Int.castRingHom (ZMod p.1)), hβ.map _, hirr⟩
          fun heq ↦ hne (congr_arg Subtype.val heq))⟩

private lemma walkFiberEvent_measurable_and_prob (p : Nat.Primes) (n : ℕ) :
    let _ : Fact p.1.Prime := ⟨p.2⟩
    MeasurableSet (walkFiberEvent p n) ∧
      (Measure.infinitePi (fun β : MonicIrredPoly (ZMod p.1) ↦
          localPieceSymVecMeasure n ⟨p, β⟩)).real (walkFiberEvent p n) =
        (∏' β : MonicIrredPoly (ZMod p.1),
          (localPieceSymVecMeasure n ⟨p, β⟩).real
            { Mz | Subsingleton (matrixVecCoker Mz.1.1 Mz.2) }) +
        ∑ a : ZMod p.1,
          (localPieceSymVecMeasure n ⟨p, linearMonicIrredPoly a⟩).real
            { Mz | Nonempty (matrixVecCoker Mz.1.1 Mz.2 ≃ₗ[Polynomial ℤ]
              (Polynomial (ZMod p.1) ⧸ Ideal.span {Polynomial.X - Polynomial.C a})) } *
          ∏' (β : { β : MonicIrredPoly (ZMod p.1) // β.1 ≠ Polynomial.X - Polynomial.C a }),
            (localPieceSymVecMeasure n ⟨p, β.1⟩).real
              { Mz | Subsingleton (matrixVecCoker Mz.1.1 Mz.2) } := by
  let _ : Fact p.1.Prime := ⟨p.2⟩
  let _ : ∀ β : MonicIrredPoly (ZMod p.1),
      IsProbabilityMeasure (localPieceSymVecMeasure n ⟨p, β⟩) :=
    fun β ↦ isProbabilityMeasure_localPieceSymVecMeasure n ⟨p, β⟩
  have _ : Countable (MonicIrredPoly (ZMod p.1)) :=
    Function.Injective.countable (f := fun β : MonicIrredPoly (ZMod p.1) ↦ (⟨p, β⟩ : PrimeIrredIdx))
      fun _ _ h ↦ by cases h; rfl
  obtain ⟨hmeas, hprob⟩ := infinitePi_real_all_or_unique
    (fun β : MonicIrredPoly (ZMod p.1) ↦ localPieceSymVecMeasure n ⟨p, β⟩)
    (idx := linearMonicIrredPoly (F := ZMod p.1))
    (P := fun β ↦ { Mz | Subsingleton (matrixVecCoker Mz.1.1 Mz.2) })
    (Q := fun a ↦ { Mz | Nonempty (matrixVecCoker Mz.1.1 Mz.2 ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p.1) ⧸ Ideal.span {Polynomial.X - Polynomial.C a})) })
    (fun _ _ hab ↦ Polynomial.C_injective (sub_right_inj.mp (congr_arg Subtype.val hab)))
    (fun β ↦ measurableSet_symMatrixVec_subsingleton p.1 (liftMonicPoly β.1)
      (monic_liftMonicPoly β.1) (irreducible_map_liftMonicPoly β) n)
    (fun a ↦ by
      have hmap := map_liftMonicPoly (linearMonicIrredPoly a).1 (linearMonicIrredPoly a).2.1
      rw [coe_linearMonicIrredPoly] at hmap; rw [← hmap]
      exact measurableSet_symMatrixVecCoker_iso_fq p.1 (liftMonicPoly (linearMonicIrredPoly a).1)
        (monic_liftMonicPoly (linearMonicIrredPoly a).1)
        (irreducible_map_liftMonicPoly (linearMonicIrredPoly a)) n)
    (fun a ↦ Set.disjoint_left.mpr fun _ hsub ⟨e⟩ ↦ by
      have h10 : (1 : Polynomial (ZMod p.1) ⧸ Ideal.span {Polynomial.X - Polynomial.C a}) = 0 :=
        @Subsingleton.elim _ (e.toEquiv.subsingleton_congr.mp hsub) _ _
      have hdeg := Polynomial.natDegree_le_of_dvd
        (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h10)) one_ne_zero
      rw [Polynomial.natDegree_one, Polynomial.natDegree_X_sub_C] at hdeg; omega)
  refine ⟨hmeas, hprob.trans ?_⟩
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ congr_arg _ ?_
  let eSub : { β : MonicIrredPoly (ZMod p.1) // β.1 ≠ Polynomial.X - Polynomial.C a } ≃
      { β : MonicIrredPoly (ZMod p.1) // β ≠ linearMonicIrredPoly a } :=
    Equiv.subtypeEquivRight fun _ ↦ by simp [Subtype.ext_iff]
  exact (eSub.tprod_eq (fun β : { β : MonicIrredPoly (ZMod p.1) // β ≠ linearMonicIrredPoly a } ↦
    (localPieceSymVecMeasure n ⟨p, β.1⟩).real
      { Mz | Subsingleton (matrixVecCoker Mz.1.1 Mz.2) })).symm

private lemma symProfiniteWalkConditionW_set_meas_and_prob (sP : Set Nat.Primes) (n : ℕ) :
    MeasurableSet { Mz : SymMatrix R̂ n × (Fin n → R̂) |
        ∀ p ∈ sP, let _ : Fact p.1.Prime := ⟨p.2⟩;
          ProfiniteConditionW p.1 (matrixVecCoker (Mz.1.1 - (profiniteCharShift ℤ n).1) Mz.2) } ∧
      ((symMatrixMeasure (profiniteHaar (Polynomial ℤ)) n).prod
          (vecMeasure (profiniteHaar (Polynomial ℤ)) n)).real
          { Mz | ∀ p ∈ sP, let _ : Fact p.1.Prime := ⟨p.2⟩;
            ProfiniteConditionW p.1 (matrixVecCoker (Mz.1.1 - (profiniteCharShift ℤ n).1) Mz.2) } =
        ∏' p : sP,
          (Measure.infinitePi (fun β : MonicIrredPoly (ZMod p.1.1) ↦
            localPieceSymVecMeasure n ⟨p.1, β⟩)).real (walkFiberEvent p.1 n) := by
  let _ : ∀ idx : PrimeIrredIdx, IsProbabilityMeasure (localPieceSymVecMeasure n idx) :=
    isProbabilityMeasure_localPieceSymVecMeasure n
  obtain ⟨hall_meas, hall_prob⟩ := primeIrred_infinitePi_real_forall_primes
    (localPieceSymVecMeasure n) sP (Ep := fun p ↦ walkFiberEvent p n)
    (fun p _ ↦ (walkFiberEvent_measurable_and_prob p n).1)
  have hshift_meas : Measurable (fun Mz : SymMatrix R̂ n × (Fin n → R̂) ↦
      (Mz.1 - profiniteCharShift ℤ n, Mz.2)) := by
    have hsub : (· - profiniteCharShift ℤ n : SymMatrix R̂ n → SymMatrix R̂ n) =
        (-profiniteCharShift ℤ n + ·) := funext fun M ↦ sub_eq_neg_add M _
    exact (hsub ▸ measurable_const_add (-profiniteCharShift ℤ n)).prodMap measurable_id
  have hpre0 : { Mz : SymMatrix R̂ n × (Fin n → R̂) |
      ∀ p ∈ sP, let _ : Fact p.1.Prime := ⟨p.2⟩;
        ProfiniteConditionW p.1 (matrixVecCoker Mz.1.1 Mz.2) } =
      profiniteSymVecPiMap n ⁻¹'
        { ω | ∀ p ∈ sP, (fun β : MonicIrredPoly (ZMod p.1) ↦ ω ⟨p, β⟩) ∈ walkFiberEvent p n } := by
    ext Mz; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact forall₂_congr fun p _ ↦ profiniteConditionW_iff_mem_walkFiberEvent p Mz
  have hmeas0 : MeasurableSet { Mz : SymMatrix R̂ n × (Fin n → R̂) |
      ∀ p ∈ sP, let _ : Fact p.1.Prime := ⟨p.2⟩;
        ProfiniteConditionW p.1 (matrixVecCoker Mz.1.1 Mz.2) } :=
    hpre0 ▸ hall_meas.preimage (measurable_profiniteSymVecPiMap n)
  have hpre_s : { Mz : SymMatrix R̂ n × (Fin n → R̂) |
      ∀ p ∈ sP, let _ : Fact p.1.Prime := ⟨p.2⟩;
        ProfiniteConditionW p.1 (matrixVecCoker (Mz.1.1 - (profiniteCharShift ℤ n).1) Mz.2) } =
      (fun Mz : SymMatrix R̂ n × (Fin n → R̂) ↦ (Mz.1 - profiniteCharShift ℤ n, Mz.2)) ⁻¹'
        { Mz | ∀ p ∈ sP, let _ : Fact p.1.Prime := ⟨p.2⟩;
          ProfiniteConditionW p.1 (matrixVecCoker Mz.1.1 Mz.2) } := by
    ext ⟨M, z⟩; simp only [Set.mem_preimage, Set.mem_ofPred_eq, SymMatrix.coe_sub]
  refine ⟨hpre_s ▸ hmeas0.preimage hshift_meas, ?_⟩
  rw [hpre_s, Measure.real, ← Measure.map_apply hshift_meas hmeas0,
    map_charShift_symMatrixVecMeasure ℤ n, hpre0,
    ← Measure.map_apply (measurable_profiniteSymVecPiMap n) hall_meas,
    map_profiniteSymVecPiMap_eq_infinitePi n, ← Measure.real_def, hall_prob]

private lemma tprod_singleton_primes {α : Type*} [CommMonoid α] [TopologicalSpace α]
    (p : Nat.Primes) (f : Nat.Primes → α) :
    (∏' q : ({p} : Set Nat.Primes), f q.1) = f p := by
  rw [tprod_eq_prod (s := {⟨p, Set.mem_singleton p⟩}) fun q hq ↦
    absurd (Subtype.ext (Set.mem_singleton_iff.mp q.2)) (by simpa using hq), Finset.prod_singleton]

private lemma symProfiniteWalkConditionW_singleton_set (p : ℕ) [Fact p.Prime] (n : ℕ) :
    { Mz : SymMatrix R̂ n × (Fin n → R̂) |
      ProfiniteConditionW p (matrixVecCoker (Mz.1.1 - (profiniteCharShift ℤ n).1) Mz.2) } =
    { Mz | ∀ q ∈ ({⟨p, Fact.out⟩} : Set Nat.Primes), let _ : Fact q.1.Prime := ⟨q.2⟩;
      ProfiniteConditionW q.1 (matrixVecCoker (Mz.1.1 - (profiniteCharShift ℤ n).1) Mz.2) } := by
  ext Mz; simp only [Set.mem_ofPred_eq]
  exact ⟨fun h q hq ↦ by obtain rfl : q = ⟨p, Fact.out⟩ := Set.mem_singleton_iff.mp hq; exact h,
    fun h ↦ h ⟨p, Fact.out⟩ (Set.mem_singleton _)⟩

end ProfiniteFactorization

/-- Measurability of the single-prime `\mathcal{W}_p` event for `(M - x I, ζ)`. -/
theorem measurableSet_symProfiniteWalkConditionW (p : ℕ) [Fact p.Prime] (n : ℕ) :
    MeasurableSet { Mz : SymMatrix (ProfiniteRingCompletion (Polynomial ℤ)) n ×
      (Fin n → ProfiniteRingCompletion (Polynomial ℤ)) |
      ProfiniteConditionW p (matrixVecCoker (Mz.1.1 - (profiniteCharShift ℤ n).1) Mz.2) } := by
  rw [symProfiniteWalkConditionW_singleton_set p n]
  exact (symProfiniteWalkConditionW_set_meas_and_prob {⟨p, Fact.out⟩} n).1

/-- Finite-`n` independent-piece factorization (`eq:AncientVine`) of the single-prime
`\mathcal{W}_p` probability in the symmetric profinite Haar model. -/
theorem symProfiniteWalkConditionW_prob_eq (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ((symMatrixMeasure (profiniteHaar (Polynomial ℤ)) n).prod
        (vecMeasure (profiniteHaar (Polynomial ℤ)) n)).real
        { Mz | ProfiniteConditionW p
          (matrixVecCoker (Mz.1.1 - (profiniteCharShift ℤ n).1) Mz.2) } =
      (∏' β : MonicIrredPoly (ZMod p),
        ((symMatrixMeasure (localPieceHaar p (liftMonicPoly β.1) (monic_liftMonicPoly β.1)
            (irreducible_map_liftMonicPoly β)) n).prod
          (vecMeasure (localPieceHaar p (liftMonicPoly β.1) (monic_liftMonicPoly β.1)
            (irreducible_map_liftMonicPoly β)) n)).real
          { Mz | Subsingleton (matrixVecCoker Mz.1.1 Mz.2) }) +
      ∑ a : ZMod p,
        ((symMatrixMeasure (localPieceHaar p (liftMonicPoly (linearMonicIrredPoly a).1)
            (monic_liftMonicPoly (linearMonicIrredPoly a).1)
            (irreducible_map_liftMonicPoly (linearMonicIrredPoly a))) n).prod
          (vecMeasure (localPieceHaar p (liftMonicPoly (linearMonicIrredPoly a).1)
            (monic_liftMonicPoly (linearMonicIrredPoly a).1)
            (irreducible_map_liftMonicPoly (linearMonicIrredPoly a))) n)).real
          { Mz | Nonempty (matrixVecCoker Mz.1.1 Mz.2 ≃ₗ[Polynomial ℤ]
            (Polynomial (ZMod p) ⧸ Ideal.span {Polynomial.X - Polynomial.C a})) } *
        ∏' (β : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a }),
          ((symMatrixMeasure (localPieceHaar p (liftMonicPoly β.1.1) (monic_liftMonicPoly β.1.1)
              (irreducible_map_liftMonicPoly β.1)) n).prod
            (vecMeasure (localPieceHaar p (liftMonicPoly β.1.1) (monic_liftMonicPoly β.1.1)
              (irreducible_map_liftMonicPoly β.1)) n)).real
            { Mz | Subsingleton (matrixVecCoker Mz.1.1 Mz.2) } := by
  let pP : Nat.Primes := ⟨p, Fact.out⟩
  rw [symProfiniteWalkConditionW_singleton_set p n,
    (symProfiniteWalkConditionW_set_meas_and_prob {pP} n).2]
  have hs := tprod_singleton_primes pP fun q ↦
    (Measure.infinitePi (fun β : MonicIrredPoly (ZMod q.1) ↦
      localPieceSymVecMeasure n ⟨q, β⟩)).real (walkFiberEvent q n)
  have hfib := (walkFiberEvent_measurable_and_prob pP n).2
  dsimp only [localPieceSymVecMeasure, pP] at hfib ⊢
  exact hs.trans hfib

/-- Measurability of the multi-prime `\mathcal{W}_p` event across `sP : Set Nat.Primes`. -/
theorem measurableSet_symProfiniteWalkConditionW_set (sP : Set Nat.Primes) (n : ℕ) :
    MeasurableSet { Mz : SymMatrix (ProfiniteRingCompletion (Polynomial ℤ)) n ×
      (Fin n → ProfiniteRingCompletion (Polynomial ℤ)) |
      ∀ p ∈ sP, let _ : Fact p.1.Prime := ⟨p.2⟩;
        ProfiniteConditionW p.1 (matrixVecCoker (Mz.1.1 - (profiniteCharShift ℤ n).1) Mz.2) } :=
  (symProfiniteWalkConditionW_set_meas_and_prob sP n).1

/-- Finite-`n` multi-prime independence factorization (`eq:NiftyVine`) over any
`sP : Set Nat.Primes`. -/
theorem symProfiniteWalkConditionW_set_prob_eq (sP : Set Nat.Primes) (n : ℕ) :
    ((symMatrixMeasure (profiniteHaar (Polynomial ℤ)) n).prod
        (vecMeasure (profiniteHaar (Polynomial ℤ)) n)).real
        { Mz | ∀ p ∈ sP, let _ : Fact p.1.Prime := ⟨p.2⟩;
          ProfiniteConditionW p.1 (matrixVecCoker (Mz.1.1 - (profiniteCharShift ℤ n).1) Mz.2) } =
      ∏' p : sP,
        let _ : Fact p.1.1.Prime := ⟨p.1.2⟩
        ((symMatrixMeasure (profiniteHaar (Polynomial ℤ)) n).prod
          (vecMeasure (profiniteHaar (Polynomial ℤ)) n)).real
          { Mz | ProfiniteConditionW p.1.1
            (matrixVecCoker (Mz.1.1 - (profiniteCharShift ℤ n).1) Mz.2) } := by
  rw [(symProfiniteWalkConditionW_set_meas_and_prob sP n).2]
  refine tprod_congr fun p ↦ ?_
  let _ : Fact p.1.1.Prime := ⟨p.1.2⟩
  rw [(walkFiberEvent_measurable_and_prob p.1 n).2, symProfiniteWalkConditionW_prob_eq p.1.1 n]
  rfl

/-! ### Part 3: Limiting probabilities (Theorem 4.11) -/

private lemma half_le_tprod_symOddShift {q : ℝ} (hq : 2 ≤ q) :
    1 / 2 ≤ ∏' i : ℕ, (1 - 1 / q ^ (2 * (i + 1) + 1)) := by
  have hr_lt : 1 / q ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  have hfun : (fun i : ℕ ↦ 1 / q ^ (2 * (i + 1) + 1)) =
      fun i : ℕ ↦ (1 / q ^ 3) * (1 / q ^ 2) ^ i := by
    ext i; rw [_root_.one_div_pow, one_div_mul_one_div, ← pow_mul, ← pow_add]; congr 2; ring
  have hsum : Summable (fun i : ℕ ↦ 1 / q ^ (2 * (i + 1) + 1)) :=
    hfun ▸ (summable_geometric_of_lt_one (by positivity) hr_lt).mul_left _
  have htsum : (∑' i : ℕ, 1 / q ^ (2 * (i + 1) + 1)) ≤ 1 / 2 := by
    rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr_lt]
    have h1 : 1 / q ^ 3 ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have h2 : 1 / q ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have h3 : (1 - 1 / q ^ 2)⁻¹ ≤ 4 / 3 := by
      linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) (by linarith : 3 / 4 ≤ 1 - 1 / q ^ 2),
        show (3 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num]
    exact (mul_le_mul h1 h3 (by positivity) (by norm_num)).trans (by norm_num)
  linarith [(tprod_one_sub_bounds (a := fun i ↦ 1 / q ^ (2 * (i + 1) + 1)) (fun _ ↦ by positivity)
    (fun _ ↦ div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)) hsum).2.2]

private lemma one_fourth_le_walkSymPieceLimit (p : ℕ) [Fact p.Prime]
    (β : MonicIrredPoly (ZMod p)) : 1 / 4 ≤ walkSymPieceLimit p β := by
  set q : ℝ := (p : ℝ) ^ β.1.natDegree
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr (Fact.out : p.Prime).two_le
  have hq : 2 ≤ q := (pow_one (2 : ℝ)).symm.trans_le ((pow_le_pow_left₀ (by positivity) hp2 1).trans
    (pow_le_pow_right₀ (by linarith) β.2.2.natDegree_pos))
  have h1q2 : 3 / 4 ≤ 1 - 1 / q ^ 2 := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (by nlinarith : (4 : ℝ) ≤ q ^ 2)]
  rw [walkSymPieceLimit_def]; nlinarith [half_le_tprod_symOddShift hq]

private lemma one_fourth_div_sq_le_walkSymLinearLimit (p : ℕ) [Fact p.Prime] :
    (1 / 4) * (1 / (p : ℝ) ^ 2) ≤ walkSymLinearLimit p := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr (Fact.out : p.Prime).two_le
  have h1p2 : 3 / 4 ≤ 1 - 1 / (p : ℝ) ^ 2 := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
      (by nlinarith : (4 : ℝ) ≤ (p : ℝ) ^ 2)]
  have hfac : 1 / 4 ≤ (1 - 1 / (p : ℝ) ^ 2) ^ 2 *
      ∏' i : ℕ, (1 - 1 / (p : ℝ) ^ (2 * (i + 1) + 1)) := by
    nlinarith [half_le_tprod_symOddShift hp2]
  rw [walkSymLinearLimit_def]
  exact ((mul_comm _ _).trans_le
    (mul_le_mul_of_nonneg_left hfac (by positivity))).trans_eq (by ring)

private lemma multipliable_walkSymPrimeFactor_sub (sP : Set Nat.Primes) :
    Multipliable (fun p : sP ↦ walkSymPrimeFactor p.1.1) := by
  have hsum : Summable (fun p : sP ↦ ‖1 - walkSymPrimeFactor p.1.1‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ by
      obtain ⟨_, hle1, hdiff⟩ := walkSymPrimeFactor_bounds p.1.2.two_le
      rwa [Real.norm_of_nonneg (sub_nonneg.mpr hle1)])
      (((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
        (Nat.Primes.coe_nat_injective.comp Subtype.val_injective)).mul_left 4)
  simpa [sub_sub_cancel] using multipliable_one_sub_of_summable hsum

/-- Theorem 4.11, multi-prime limit (`thm: HaarMainWalk`, `eq:CheekyRock`): for any set of primes
`sP : Set Nat.Primes`, the probability that `coker (M - x I, ζ)` satisfies `\mathcal{W}_p` for all
`p ∈ sP` converges as `n → ∞` to `∏' p : sP, walkSymPrimeFactor p.1.1`. -/
theorem tendsto_symProfiniteWalkConditionW_set (sP : Set Nat.Primes) :
    Filter.Tendsto
      (fun n ↦ ((symMatrixMeasure (profiniteHaar (Polynomial ℤ)) n).prod
          (vecMeasure (profiniteHaar (Polynomial ℤ)) n)).real
        { Mz | ∀ p ∈ sP, let _ : Fact p.1.Prime := ⟨p.2⟩;
          ProfiniteConditionW p.1 (matrixVecCoker (Mz.1.1 - (profiniteCharShift ℤ n).1) Mz.2) })
      Filter.atTop (𝓝 (∏' p : sP, walkSymPrimeFactor p.1.1)) := by
  obtain ⟨c₇, hc₇⟩ := exists_uniform_prime_tprod_add_sum_bounds
    (c₁ := 1 / 4) (C := 24) (by norm_num) (by norm_num) 2 2
  let W : ℕ → Nat.Primes → ℝ := fun n p ↦
    let _ : Fact p.1.Prime := ⟨p.2⟩
    ((symMatrixMeasure (profiniteHaar (Polynomial ℤ)) n).prod
        (vecMeasure (profiniteHaar (Polynomial ℤ)) n)).real
      { Mz | ProfiniteConditionW p.1 (matrixVecCoker (Mz.1.1 - (profiniteCharShift ℤ n).1) Mz.2) }
  have hbound : ∀ ⦃n : ℕ⦄, c₇ + 1 < n → ∀ p : sP,
      (1 - 1 / (p.1.1 : ℝ) ^ (n - c₇)) * walkSymPrimeFactor p.1.1 ≤ W n p.1 ∧
        W n p.1 ≤ (1 + 1 / (p.1.1 : ℝ) ^ (n - c₇)) * walkSymPrimeFactor p.1.1 := by
    intro n hn p
    let _ : Fact p.1.1.Prime := ⟨p.1.2⟩
    let P : ℕ → MonicIrredPoly (ZMod p.1.1) → ℝ := fun m β ↦
      (localPieceSymVecMeasure m ⟨p.1, β⟩).real { Mz | Subsingleton (matrixVecCoker Mz.1.1 Mz.2) }
    let Q : ℕ → ZMod p.1.1 → ℝ := fun m a ↦
      (localPieceSymVecMeasure m ⟨p.1, linearMonicIrredPoly a⟩).real
        { Mz | Nonempty (matrixVecCoker Mz.1.1 Mz.2 ≃ₗ[Polynomial ℤ]
          (Polynomial (ZMod p.1.1) ⧸ Ideal.span {Polynomial.X - Polynomial.C a})) }
    have hdeg : ∀ β : MonicIrredPoly (ZMod p.1.1), (liftMonicPoly β.1).natDegree = β.1.natDegree :=
      fun β ↦ by rw [← (monic_liftMonicPoly β.1).natDegree_map (Int.castRingHom (ZMod p.1.1)),
        map_liftMonicPoly β.1 β.2.1]
    have herrP : ∀ ⦃m : ℕ⦄, 2 ≤ m → ∀ β : MonicIrredPoly (ZMod p.1.1),
        |P m β - walkSymPieceLimit p.1.1 β| ≤ 24 / ((p.1.1 : ℝ) ^ β.1.natDegree) ^ m := by
      intro m hm β
      have hlem := abs_symMatrixVec_subsingleton_sub_limit_le p.1.1 (liftMonicPoly β.1)
        (monic_liftMonicPoly β.1) (irreducible_map_liftMonicPoly β) (by omega : 1 ≤ m)
      rw [hdeg β, ← walkSymPieceLimit_def p.1.1 β] at hlem
      exact hlem.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    have herrQ : ∀ ⦃m : ℕ⦄, 2 ≤ m → ∀ a : ZMod p.1.1,
        |Q m a - walkSymLinearLimit p.1.1| ≤
          (24 / (p.1.1 : ℝ) ^ (m - 2)) * walkSymLinearLimit p.1.1 := by
      intro m hm a
      have hlem := abs_symMatrixVec_iso_fq_sub_limit_le p.1.1
        (liftMonicPoly (linearMonicIrredPoly a).1) (monic_liftMonicPoly (linearMonicIrredPoly a).1)
        (irreducible_map_liftMonicPoly (linearMonicIrredPoly a)) hm
      have hmap_a : (liftMonicPoly (linearMonicIrredPoly a).1).map
          (Int.castRingHom (ZMod p.1.1)) = Polynomial.X - Polynomial.C a :=
        map_liftMonicPoly (linearMonicIrredPoly a).1 (linearMonicIrredPoly a).2.1
      rw [hdeg (linearMonicIrredPoly a), natDegree_linearMonicIrredPoly, hmap_a, pow_one,
        ← walkSymLinearLimit_def p.1.1] at hlem
      have hdiv_eq : 6 / (p.1.1 : ℝ) ^ m =
          (24 / (p.1.1 : ℝ) ^ (m - 2)) * ((1 / 4) * (1 / (p.1.1 : ℝ) ^ 2)) := by
        rw [show (p.1.1 : ℝ) ^ m = (p.1.1 : ℝ) ^ (m - 2) * (p.1.1 : ℝ) ^ 2 by
          rw [← pow_add, Nat.sub_add_cancel hm]]; ring
      exact hlem.trans (hdiv_eq ▸ mul_le_mul_of_nonneg_left
        (one_fourth_div_sq_le_walkSymLinearLimit p.1.1) (by positivity))
    have hstep := hc₇ p.1.1 (one_fourth_le_walkSymPieceLimit p.1.1)
      (multipliable_walkSymPieceLimit p.1.1)
      (fun _ ↦ le_trans (by positivity) (one_fourth_div_sq_le_walkSymLinearLimit p.1.1))
      herrP herrQ hn
    dsimp only [P, Q, localPieceSymVecMeasure] at hstep
    rw [tprod_add_sum_walkSymPieceLimit p.1.1, ← walkSymPrimeFactor_def p.1.1,
      ← symProfiniteWalkConditionW_prob_eq p.1.1 n] at hstep
    exact hstep
  exact (tendsto_tprod_primes_of_uniform_rel_bounds sP (W := W)
    (W_inf := fun p ↦ walkSymPrimeFactor p.1) (c₀ := 1 / 4) (by norm_num)
    (fun p ↦ (walkSymPrimeFactor_bounds p.1.2.two_le).1)
    (multipliable_walkSymPrimeFactor_sub sP) c₇ hbound).congr fun n ↦
      (symProfiniteWalkConditionW_set_prob_eq sP n).symm

/-- Theorem 4.11, single-prime limit (`thm: HaarMainWalk`, `eq:SlowWisp`): for every prime `p`,
the probability that `coker (M - x I, ζ)` satisfies `\mathcal{W}_p` converges as `n → ∞` to
`walkSymPrimeFactor p`. -/
theorem tendsto_symProfiniteWalkConditionW (p : ℕ) [Fact p.Prime] :
    Filter.Tendsto
      (fun n ↦ ((symMatrixMeasure (profiniteHaar (Polynomial ℤ)) n).prod
          (vecMeasure (profiniteHaar (Polynomial ℤ)) n)).real
        { Mz | ProfiniteConditionW p
          (matrixVecCoker (Mz.1.1 - (profiniteCharShift ℤ n).1) Mz.2) })
      Filter.atTop (𝓝 (walkSymPrimeFactor p)) := by
  let pP : Nat.Primes := ⟨p, Fact.out⟩
  exact ((tprod_singleton_primes pP (fun q ↦ walkSymPrimeFactor q.1)) ▸
    tendsto_symProfiniteWalkConditionW_set ({pP} : Set Nat.Primes)).congr fun n ↦
      congr_arg _ (symProfiniteWalkConditionW_singleton_set p n).symm

end Papers.arxiv_2603_26932

end
