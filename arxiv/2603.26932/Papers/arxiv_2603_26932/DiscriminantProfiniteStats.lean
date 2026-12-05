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

public import Papers.arxiv_2603_26932.LocalIdealHaarProbs
public import Papers.arxiv_2603_26932.ProfinitePieceAlgebra
public import Papers.arxiv_2603_26932.ProfiniteProductLimits
public import Papers.arxiv_2603_26932.DiscriminantCharacterization

import Mathlib.Analysis.PSeries
import Papers.arxiv_2603_26932.LocalRingReduction

/-!
# Profinite Discriminant Statistics (`arXiv:2603.26932v1`, Section 4.4)

Formalization of Section 4.4 of Nikita Lvov and Alexander Van Werde, *On the satisfaction
frequency of spectral characterization conditions* (`arXiv:2603.26932v1`), under standard Lean
axioms: local piece estimates (Lemmas 4.14–4.16), finite-`n` independent-piece factorizations,
and the limiting profinite Haar probabilities for `\mathcal{D}_p^1`,
`\mathcal{D}_p^1 ∨ \mathcal{D}_p^2`, and `\mathcal{D}^*` (Theorem 4.17).

## Source correspondence

* Section 4.4, Lemma 4.14 (`lem: CokMp_Trivial`, `eq:LazyKnot`):
  `abs_symMatrix_mod_p_subsingleton_sub_limit_le`.
* Section 4.4, Lemma 4.15 (`lem: CokMp_Fq`, `eq:ZippyWok`):
  `abs_symMatrix_mod_p_iso_fq_sub_limit_le`.
* Section 4.4, Lemma 4.16 (`lem: D2`, `eq:DangerousNet`):
  `abs_symMatrix_d2_iso_sub_limit_le`.
* Section 4.4, Theorem 4.17 (`thm: MainHaarDisc`, `eq:StormyCity`, `eq:FuzzyGut`, `eq:SillyKey`):
  `ProfiniteConditionDStar`, `tendsto_symProfiniteDiscConditionD1`,
  `tendsto_symProfiniteDiscConditionD1OrD2`, `tendsto_symProfiniteDiscConditionDStar`.
-/

public section

namespace Papers.arxiv_2603_26932

open Matrix Polynomial MeasureTheory Filter
open scoped ENNReal Topology Pointwise

universe u

/-! ### Part 1: Profinite condition `\mathcal{D}^*` -/

/-- Condition `\mathcal{D}^*` in Theorem 4.17 (`thm: MainHaarDisc`, `main.tex` line 1333):
`\mathcal{D}_2^1` holds at `p = 2`, and `\mathcal{D}_p^1 ∨ \mathcal{D}_p^2` holds at every odd
prime `p`. -/
def ProfiniteConditionDStar (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜] : Prop :=
  ProfiniteConditionD1 2 𝓜 ∧ ∀ p : ℕ, (hp : p.Prime) → Odd p →
    let _ : Fact p.Prime := ⟨hp⟩; ProfiniteConditionD1 p 𝓜 ∨ ProfiniteConditionD2 p 𝓜

theorem profiniteConditionDStar_def (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜] :
    ProfiniteConditionDStar 𝓜 = (ProfiniteConditionD1 2 𝓜 ∧ ∀ p : ℕ, (hp : p.Prime) → Odd p →
      let _ : Fact p.Prime := ⟨hp⟩; ProfiniteConditionD1 p 𝓜 ∨ ProfiniteConditionD2 p 𝓜) := by rfl

@[simp] theorem profiniteConditionDStar_iff (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜] :
    ProfiniteConditionDStar 𝓜 ↔ (ProfiniteConditionD1 2 𝓜 ∧ ∀ p : ℕ, (hp : p.Prime) → Odd p →
      let _ : Fact p.Prime := ⟨hp⟩; ProfiniteConditionD1 p 𝓜 ∨ ProfiniteConditionD2 p 𝓜) := by rfl

/-! ### Part 2: Local piece probability estimates (Lemmas 4.14–4.16) -/

private noncomputable def quotSMulTopEquiv {R M N : Type*} [CommRing R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] (e : M ≃ₗ[R] N) (r : R) :
    (M ⧸ (r • (⊤ : Submodule R M))) ≃ₗ[R] (N ⧸ (r • (⊤ : Submodule R N))) :=
  Submodule.Quotient.equiv _ _ e (by
    ext y; simp only [Submodule.mem_map, Submodule.mem_smul_pointwise_iff_exists,
      Submodule.mem_top, true_and]
    exact ⟨fun ⟨_, ⟨x, rfl⟩, hy⟩ ↦ ⟨e x, by rw [← hy, ← e.map_smul]; rfl⟩, fun ⟨x, hx⟩ ↦
      ⟨r • e.symm x, ⟨e.symm x, rfl⟩, by change e _ = y; rw [e.map_smul, e.apply_symm_apply, hx]⟩⟩)

private def LocalModPIsoFq (p : ℕ) (β : Polynomial ℤ) (N : Type*) [AddCommGroup N]
    [Module (Polynomial ℤ) N] : Prop :=
  Nonempty ((N ⧸ ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) N))) ≃ₗ[Polynomial ℤ]
    (Polynomial (ZMod p) ⧸ Ideal.span {β.map (Int.castRingHom (ZMod p))}))

private def LocalD2Pred (p : ℕ) (β : Polynomial ℤ) (N : Type*) [AddCommGroup N]
    [Module (Polynomial ℤ) N] : Prop :=
  Nonempty ((N ⧸ ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) N))) ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {(β.map (Int.castRingHom (ZMod p))) ^ 2})) ∧
    Nonempty ((N ⧸ (β • (⊤ : Submodule (Polynomial ℤ) N))) ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {β.map (Int.castRingHom (ZMod p))}))

private lemma localD2Pred_congr {p : ℕ} {β : Polynomial ℤ} {N₁ N₂ : Type*}
    [AddCommGroup N₁] [AddCommGroup N₂] [Module (Polynomial ℤ) N₁] [Module (Polynomial ℤ) N₂]
    (e : N₁ ≃ₗ[Polynomial ℤ] N₂) : LocalD2Pred p β N₁ ↔ LocalD2Pred p β N₂ :=
  let ep := quotSMulTopEquiv e (p : Polynomial ℤ); let eβ := quotSMulTopEquiv e β
  and_congr ⟨fun ⟨f⟩ ↦ ⟨ep.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨ep.trans f⟩⟩
    ⟨fun ⟨f⟩ ↦ ⟨eβ.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨eβ.trans f⟩⟩

private lemma two_le_prime_pow_pos (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 0 < d) :
    (2 : ℝ) ≤ (p : ℝ) ^ d := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr (Fact.out : p.Prime).two_le
  exact (pow_one (2 : ℝ)).symm.trans_le
    ((pow_le_pow_left₀ (by positivity) hp2 1).trans (pow_le_pow_right₀ (by linarith) hd))

section LocalPieceEstimates

variable (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
  (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))

local notation "𝒪" => LocalPieceRingBorel p β hβ hirr
local notation "μ" => localPieceHaar p β hβ hirr
local notation "βbar" => Polynomial.map (Int.castRingHom (ZMod p)) β
local notation "πM" => RingHom.mapMatrix (IsLocalRing.residue 𝒪)

private lemma symMatrix_rank_sub_limit_le_disc {n k : ℕ} (hk : k ≤ n) :
    |(symMatrixMeasure μ n).real { M : SymMatrix 𝒪 n | (πM M.1).rank = n - k } -
        symRankLimitProb (p ^ β.natDegree) k| ≤ 3 / ((p : ℝ) ^ β.natDegree) ^ n := by
  have h := abs_symMatrixMeasure_residue_rank_sub_limit_le
    (isOpen_maximalIdeal_localPieceRingBorel p β hβ hirr) hk
  rw [card_residueField_localPieceRingBorel p β hβ hirr] at h
  simpa [localPieceHaar_def, ringHaar_def, Nat.cast_pow] using h

private lemma abs_rank1_coker_err_le {n : ℕ} (hn : 1 ≤ n)
    {E : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) 𝒪 → Prop}
    (hE_inv : ∀ {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) 𝒪) (B : Matrix (Fin m₂) (Fin m₂) 𝒪),
      Nonempty (matrixCoker A ≃ₗ[𝒪] matrixCoker B) → (E A ↔ E B))
    (hS_meas : MeasurableSet { M : SymMatrix 𝒪 n | E M.1 })
    (hS_rk : ∀ M : Matrix (Fin n) (Fin n) 𝒪, E M → (πM M).rank = n - 1)
    {a c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ha : ((p : ℝ) ^ β.natDegree - 1)⁻¹ * c = a)
    (h1 : (symMatrixMeasure (idealHaar (IsLocalRing.maximalIdeal 𝒪)) 1).real
      { K | E (K.map Subtype.val).1 } = c) :
    |(symMatrixMeasure μ n).real { M : SymMatrix 𝒪 n | E M.1 } -
        a * ∏' i : ℕ, (1 - 1 / ((p : ℝ) ^ β.natDegree) ^ (2 * i + 1))| ≤
      3 / ((p : ℝ) ^ β.natDegree) ^ n := by
  have hS_eq : { M : SymMatrix 𝒪 n | E M.1 } =
      { M : SymMatrix 𝒪 n | (πM M.1).rank = n - 1 } ∩ { M : SymMatrix 𝒪 n | E M.1 } :=
    Set.ext fun M ↦ ⟨fun h ↦ ⟨hS_rk M.1 h, h⟩, And.right⟩
  have hlim : symRankLimitProb (p ^ β.natDegree) 1 * c =
      a * ∏' i : ℕ, (1 - 1 / ((p : ℝ) ^ β.natDegree) ^ (2 * i + 1)) := by
    rw [symRankLimitProb_def]
    simp only [Finset.Icc_self, Finset.prod_singleton, pow_one, Nat.cast_pow]
    rw [mul_right_comm, ha]
  rw [hS_eq, Measure.real, symMatrixMeasure_localPieceHaar_residue_rank_inter_coker_eq
      p β hβ hirr (n := n) (k := 1) hn hE_inv hS_meas, ENNReal.toReal_mul, ← Measure.real_def,
    ← Measure.real_def, h1, ← hlim, ← sub_mul, abs_mul, abs_of_nonneg hc0]
  exact (mul_le_mul (symMatrix_rank_sub_limit_le_disc p β hβ hirr (k := 1) hn) hc1 hc0
    (by positivity)).trans_eq (mul_one _)

/-- Lemma 4.14 (`lem: CokMp_Trivial`, `eq:LazyKnot`, `main.tex` lines 1266–1275): for every
`n ≥ 1`, the probability that `matrixCoker M ⧸ (p • ⊤)` is trivial under `symMatrixMeasure μ n`
lies within `3 / q^n` of `∏' i, (1 - 1 / q ^ (2 * i + 1))`, where `q = p ^ deg β`. -/
theorem abs_symMatrix_mod_p_subsingleton_sub_limit_le {n : ℕ} (hn : 1 ≤ n) :
    |(symMatrixMeasure (localPieceHaar p β hβ hirr) n).real
        { M | Subsingleton (matrixCoker M.1 ⧸
            ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) (matrixCoker M.1)))) } -
      ∏' i : ℕ, (1 - 1 / ((p : ℝ) ^ β.natDegree) ^ (2 * i + 1))| ≤
      3 / ((p : ℝ) ^ β.natDegree) ^ n := by
  have hset : { M : SymMatrix 𝒪 n | Subsingleton (matrixCoker M.1 ⧸
      ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) (matrixCoker M.1)))) } =
      { M : SymMatrix 𝒪 n | (πM M.1).rank = n - 0 } :=
    Set.ext fun M ↦ subsingleton_matrixCoker_mod_polyNatCast_iff_residue_rank p β hβ hirr M.1
  have hlim : symRankLimitProb (p ^ β.natDegree) 0 =
      ∏' i : ℕ, (1 - 1 / ((p : ℝ) ^ β.natDegree) ^ (2 * i + 1)) := by
    rw [symRankLimitProb_def]
    simp only [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.prod_empty, one_mul, Nat.cast_pow]
  rw [hset, ← hlim]
  exact symMatrix_rank_sub_limit_le_disc p β hβ hirr (le_trans (Nat.zero_le 1) hn)

/-- Lemma 4.15 (`lem: CokMp_Fq`, `eq:ZippyWok`, `main.tex` lines 1277–1294): for every `n ≥ 1`,
the probability that `matrixCoker M ⧸ (p • ⊤) ≃ₗ[ℤ[X]] 𝔽_q` under `symMatrixMeasure μ n` lies
within `3 / q^n` of `(1 / q) * ∏' i, (1 - 1 / q ^ (2 * i + 1))`, where `q = p ^ deg β`. -/
theorem abs_symMatrix_mod_p_iso_fq_sub_limit_le {n : ℕ} (hn : 1 ≤ n) :
    |(symMatrixMeasure (localPieceHaar p β hβ hirr) n).real
        { M | Nonempty ((matrixCoker M.1 ⧸
            ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) (matrixCoker M.1))))
          ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) } -
      (1 / ((p : ℝ) ^ β.natDegree)) *
        ∏' i : ℕ, (1 - 1 / ((p : ℝ) ^ β.natDegree) ^ (2 * i + 1))| ≤
      3 / ((p : ℝ) ^ β.natDegree) ^ n := by
  have hq2 := two_le_prime_pow_pos p (natDegree_pos_of_monic_irreducible_mod p hβ hirr)
  exact abs_rank1_coker_err_le p β hβ hirr hn (E := fun A ↦ LocalModPIsoFq p β (matrixCoker A))
    (fun _ _ ⟨e⟩ ↦ let eqv := quotSMulTopEquiv (e.restrictScalars (Polynomial ℤ)) (p : Polynomial ℤ)
      ⟨fun ⟨f⟩ ↦ ⟨eqv.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨eqv.trans f⟩⟩)
    ((measurableSet_matrixCoker_mod_p_iso_fq p β hβ hirr n n).preimage measurable_subtype_coe)
    (residue_rank_of_matrixCoker_mod_p_iso_fq p β hβ hirr hn)
    (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity)))
    (sub_le_self 1 (by positivity))
    (by field_simp [show ((p : ℝ) ^ β.natDegree) ≠ 0 by linarith,
          show ((p : ℝ) ^ β.natDegree - 1) ≠ 0 by linarith])
    (symMatrix_one_mod_p_iso_fq_prob p β hβ hirr)

/-- Lemma 4.16 (`lem: D2`, `eq:DangerousNet`, `main.tex` lines 1296–1321): for every `n ≥ 1`,
the probability of the joint `D_p^2` local cokernel event under `symMatrixMeasure μ n` lies
within `3 / q^n` of `(1 / q^2) * (1 - 1 / q) * ∏' i, (1 - 1 / q ^ (2 * i + 1))`. -/
theorem abs_symMatrix_d2_iso_sub_limit_le {n : ℕ} (hn : 1 ≤ n) :
    |(symMatrixMeasure (localPieceHaar p β hβ hirr) n).real
        { M | Nonempty ((matrixCoker M.1 ⧸
              ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) (matrixCoker M.1))))
            ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ 2})) ∧
          Nonempty ((matrixCoker M.1 ⧸
              (β • (⊤ : Submodule (Polynomial ℤ) (matrixCoker M.1))))
            ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) } -
      (1 / ((p : ℝ) ^ β.natDegree) ^ 2) * (1 - 1 / ((p : ℝ) ^ β.natDegree)) *
        ∏' i : ℕ, (1 - 1 / ((p : ℝ) ^ β.natDegree) ^ (2 * i + 1))| ≤
      3 / ((p : ℝ) ^ β.natDegree) ^ n := by
  have hq2 := two_le_prime_pow_pos p (natDegree_pos_of_monic_irreducible_mod p hβ hirr)
  have hinv_le : 1 / (p : ℝ) ^ β.natDegree ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  exact abs_rank1_coker_err_le p β hβ hirr hn (E := fun A ↦ LocalD2Pred p β (matrixCoker A))
    (fun _ _ ⟨e⟩ ↦ localD2Pred_congr (e.restrictScalars (Polynomial ℤ)))
    ((measurableSet_matrixCoker_d2_iso p β hβ hirr n n).preimage measurable_subtype_coe)
    (residue_rank_of_matrixCoker_d2_iso p β hβ hirr hn) (by positivity)
    ((mul_le_mul hinv_le (pow_le_one₀ (sub_nonneg.mpr hinv_le) (sub_le_self 1 (by positivity)))
      (by positivity) zero_le_one).trans_eq (mul_one _))
    (by field_simp [show ((p : ℝ) ^ β.natDegree) ≠ 0 by linarith,
          show ((p : ℝ) ^ β.natDegree - 1) ≠ 0 by linarith])
    (symMatrix_one_d2_iso_prob p β hβ hirr)

private lemma measurableSet_symMatrix_darkTea (n : ℕ) :
    MeasurableSet { M : SymMatrix 𝒪 n | ProfinitePieceDarkTea p β (matrixCoker M.1) } := by
  have hcl : IsClopen { M : Matrix (Fin n) (Fin n) 𝒪 | (πM M).rank = n } :=
    isClopen_of_mod_maximal_pow_matrix p β hβ hirr 1 _ fun A B h ↦ by
      have heq : πM A = πM B := Matrix.ext fun i j ↦ by
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
        rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]; simpa [pow_one] using h i j
      simp only [Set.mem_ofPred_eq, heq]
  have hsub : MeasurableSet { M : SymMatrix 𝒪 n | Subsingleton (matrixCoker M.1 ⧸
      ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) (matrixCoker M.1)))) } := by
    rw [show { M : SymMatrix 𝒪 n | Subsingleton (matrixCoker M.1 ⧸
        ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) (matrixCoker M.1)))) } =
        { M : SymMatrix 𝒪 n | (πM M.1).rank = n } from
      Set.ext fun M ↦ subsingleton_matrixCoker_mod_polyNatCast_iff_residue_rank p β hβ hirr M.1]
    exact hcl.isOpen.measurableSet.preimage measurable_subtype_coe
  exact hsub.union
    ((measurableSet_matrixCoker_mod_p_iso_fq p β hβ hirr n n).preimage measurable_subtype_coe)

private lemma abs_symMatrix_darkTea_sub_limit_le {n : ℕ} (hn : 1 ≤ n) :
    |(symMatrixMeasure μ n).real { M | ProfinitePieceDarkTea p β (matrixCoker M.1) } -
        (1 + 1 / ((p : ℝ) ^ β.natDegree)) *
          ∏' i : ℕ, (1 - 1 / ((p : ℝ) ^ β.natDegree) ^ (2 * i + 1))| ≤
      6 / ((p : ℝ) ^ β.natDegree) ^ n := by
  let A : Set (SymMatrix 𝒪 n) := { M | Subsingleton (matrixCoker M.1 ⧸
    ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) (matrixCoker M.1)))) }
  let B : Set (SymMatrix 𝒪 n) := { M | LocalModPIsoFq p β (matrixCoker M.1) }
  have hB : MeasurableSet B :=
    (measurableSet_matrixCoker_mod_p_iso_fq p β hβ hirr n n).preimage measurable_subtype_coe
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ hA ⟨e⟩ ↦ by
    have h10 : (1 : Polynomial (ZMod p) ⧸ Ideal.span {βbar}) = 0 :=
      @Subsingleton.elim _ (e.toEquiv.subsingleton_congr.mp hA) _ _
    have hdeg := Polynomial.natDegree_le_of_dvd
      (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h10)) one_ne_zero
    have hpos : 1 ≤ (Polynomial.map (Int.castRingHom (ZMod p)) β).natDegree := hirr.natDegree_pos
    rw [Polynomial.natDegree_one] at hdeg; omega
  set q : ℝ := (p : ℝ) ^ β.natDegree; set T : ℝ := ∏' i : ℕ, (1 - 1 / q ^ (2 * i + 1))
  change |(symMatrixMeasure μ n).real (A ∪ B) - (1 + 1 / q) * T| ≤ 6 / q ^ n
  rw [measureReal_union hdisj hB,
    show (symMatrixMeasure μ n).real A + (symMatrixMeasure μ n).real B - (1 + 1 / q) * T =
      ((symMatrixMeasure μ n).real A - T) + ((symMatrixMeasure μ n).real B - (1 / q) * T) by ring]
  exact (abs_add_le _ _).trans ((add_le_add
    (abs_symMatrix_mod_p_subsingleton_sub_limit_le p β hβ hirr hn)
    (abs_symMatrix_mod_p_iso_fq_sub_limit_le p β hβ hirr hn)).trans_eq (by ring))

end LocalPieceEstimates

/-! ### Part 3: Finite-`n` profinite factorizations for `\mathcal{D}_p^1`, `\mathcal{D}_p^2`,
and `\mathcal{D}^*` -/

section ProfiniteFactorization

local notation "R̂" => ProfiniteRingCompletion (Polynomial ℤ)

private noncomputable def profiniteSymPiMap (n : ℕ) (M : SymMatrix R̂ n) (idx : PrimeIrredIdx) :
    SymMatrix (LocalPieceRingBorelAt idx) n := symMatrixPiMap profinitePolyBorelAlgEquiv M idx

private noncomputable def localPieceSymMeasure (n : ℕ) (idx : PrimeIrredIdx) :
    Measure (SymMatrix (LocalPieceRingBorelAt idx) n) :=
  let _ : Fact idx.1.1.Prime := ⟨idx.1.2⟩
  symMatrixMeasure (localPieceHaar idx.1.1 (liftMonicPoly idx.2.1) (monic_liftMonicPoly idx.2.1)
    (irreducible_map_liftMonicPoly idx.2)) n

private lemma isProbabilityMeasure_localPieceSymMeasure (n : ℕ) (idx : PrimeIrredIdx) :
    IsProbabilityMeasure (localPieceSymMeasure n idx) := by
  dsimp only [localPieceSymMeasure]; let _ : Fact idx.1.1.Prime := ⟨idx.1.2⟩; exact inferInstance

private lemma countable_monicIrredPoly (p : Nat.Primes) :
    let _ : Fact p.1.Prime := ⟨p.2⟩; Countable (MonicIrredPoly (ZMod p.1)) :=
  let _ : Fact p.1.Prime := ⟨p.2⟩
  Function.Injective.countable (f := fun β : MonicIrredPoly (ZMod p.1) ↦ (⟨p, β⟩ : PrimeIrredIdx))
    fun _ _ h ↦ by cases h; rfl

private noncomputable def discDarkTeaProb (p : ℕ) [Fact p.Prime] (n : ℕ)
    (β : MonicIrredPoly (ZMod p)) : ℝ :=
  (symMatrixMeasure (localPieceHaar p (liftMonicPoly β.1) (monic_liftMonicPoly β.1)
    (irreducible_map_liftMonicPoly β)) n).real
    { M | ProfinitePieceDarkTea p (liftMonicPoly β.1) (matrixCoker M.1) }

private noncomputable def discLocalD2Prob (p : ℕ) [Fact p.Prime] (n : ℕ) (a : ZMod p) : ℝ :=
  (symMatrixMeasure (localPieceHaar p (liftMonicPoly (linearMonicIrredPoly a).1)
    (monic_liftMonicPoly (linearMonicIrredPoly a).1)
    (irreducible_map_liftMonicPoly (linearMonicIrredPoly a))) n).real
    { M | LocalD2Pred p (liftMonicPoly (linearMonicIrredPoly a).1) (matrixCoker M.1) }

private noncomputable def profinitePiece_lift_equiv {n : ℕ} (p : Nat.Primes)
    (β : let _ : Fact p.1.Prime := ⟨p.2⟩; MonicIrredPoly (ZMod p.1)) (M : SymMatrix R̂ n) :
    let _ : Fact p.1.Prime := ⟨p.2⟩
    profiniteModulePiece p.1 (liftMonicPoly β.1) (monic_liftMonicPoly β.1) (matrixCoker M.1)
      ≃ₗ[Polynomial ℤ] matrixCoker (profiniteSymPiMap n M ⟨p, β⟩).1 := by
  let _ : Fact p.1.Prime := ⟨p.2⟩
  have hM_eq : M.1.map (profinitePolyToLocalPieceRing p.1 (liftMonicPoly β.1)
      (monic_liftMonicPoly β.1)) = (profiniteSymPiMap n M ⟨p, β⟩).1 := Matrix.ext fun i j ↦ by
    rw [Matrix.map_apply, profinitePolyToLocalPieceRing_liftMonicPoly ⟨p, β⟩]
    exact (profinitePolyBorelAlgEquiv_apply (M.1 i j) ⟨p, β⟩).symm
  rw [← hM_eq]; exact profiniteModulePieceMatrixCokerPolyEquiv p.1 _ (monic_liftMonicPoly β.1) M.1

private lemma darkTea_congr {p : ℕ} {β₁ β₂ : Polynomial ℤ}
    (hmod : β₁.map (Int.castRingHom (ZMod p)) = β₂.map (Int.castRingHom (ZMod p)))
    {N₁ N₂ : Type*} [AddCommGroup N₁] [AddCommGroup N₂]
    [Module (Polynomial ℤ) N₁] [Module (Polynomial ℤ) N₂] (e : N₁ ≃ₗ[Polynomial ℤ] N₂) :
    ProfinitePieceDarkTea p β₁ N₁ ↔ ProfinitePieceDarkTea p β₂ N₂ := by
  let eQ := quotSMulTopEquiv e (p : Polynomial ℤ)
  refine or_congr eQ.toEquiv.subsingleton_congr ?_
  rw [hmod]; exact ⟨fun ⟨f⟩ ↦ ⟨eQ.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨eQ.trans f⟩⟩

private def discD1FiberEvent (p : Nat.Primes) (n : ℕ) :
    Set (∀ β : MonicIrredPoly (ZMod p.1), SymMatrix (LocalPieceRingBorelAt ⟨p, β⟩) n) :=
  let _ : Fact p.1.Prime := ⟨p.2⟩
  { ω | ∀ β, ProfinitePieceDarkTea p.1 (liftMonicPoly β.1) (matrixCoker (ω β).1) }

private def discD1OrD2FiberEvent (p : Nat.Primes) (n : ℕ) :
    Set (∀ β : MonicIrredPoly (ZMod p.1), SymMatrix (LocalPieceRingBorelAt ⟨p, β⟩) n) :=
  let _ : Fact p.1.Prime := ⟨p.2⟩
  { ω | (∀ β, ProfinitePieceDarkTea p.1 (liftMonicPoly β.1) (matrixCoker (ω β).1)) ∨
    ∃ a : ZMod p.1,
      LocalD2Pred p.1 (liftMonicPoly (linearMonicIrredPoly a).1)
        (matrixCoker (ω (linearMonicIrredPoly a)).1) ∧
      ∀ β, β ≠ linearMonicIrredPoly a →
        ProfinitePieceDarkTea p.1 (liftMonicPoly β.1) (matrixCoker (ω β).1) }

private lemma profiniteConditionD1_iff_mem_fiberEvent {n : ℕ} (p : Nat.Primes)
    (M : SymMatrix R̂ n) :
    let _ : Fact p.1.Prime := ⟨p.2⟩
    ProfiniteConditionD1 p.1 (matrixCoker M.1) ↔
      (fun β : MonicIrredPoly (ZMod p.1) ↦ profiniteSymPiMap n M ⟨p, β⟩) ∈
        discD1FiberEvent p n := by
  let _ : Fact p.1.Prime := ⟨p.2⟩
  refine ⟨fun h β ↦ (darkTea_congr rfl (profinitePiece_lift_equiv p β M)).mp
      (h (liftMonicPoly β.1) (monic_liftMonicPoly β.1) (irreducible_map_liftMonicPoly β)),
    fun h β hβ hirr ↦ ?_⟩
  let βbar : MonicIrredPoly (ZMod p.1) := ⟨β.map (Int.castRingHom (ZMod p.1)), hβ.map _, hirr⟩
  exact (darkTea_congr (map_liftMonicPoly βbar.1 βbar.2.1).symm
    ((profiniteModulePieceCongr p.1 hβ (monic_liftMonicPoly βbar.1)
      (map_liftMonicPoly βbar.1 βbar.2.1).symm (matrixCoker M.1)).trans
      (profinitePiece_lift_equiv p βbar M))).mpr (h βbar)

private noncomputable def quotPolyPadicCongrEquiv (p : ℕ) [Fact p.Prime] {β₁ β₂ : Polynomial ℤ}
    (hβ₁ : β₁.Monic) (hβ₂ : β₂.Monic)
    (h : β₁.map (Int.castRingHom (ZMod p)) = β₂.map (Int.castRingHom (ZMod p)))
    {𝓜 : Type*} [AddCommGroup 𝓜] [Module R̂ 𝓜] (Q : Polynomial ℤ_[p]) :
    (profiniteModulePiece p β₁ hβ₁ 𝓜 ⧸
        ((algebraMap (Polynomial ℤ_[p]) (LocalPieceRing p β₁) Q) •
          (⊤ : Submodule (LocalPieceRing p β₁) (profiniteModulePiece p β₁ hβ₁ 𝓜))))
      ≃ₗ[Polynomial ℤ]
    (profiniteModulePiece p β₂ hβ₂ 𝓜 ⧸
        ((algebraMap (Polynomial ℤ_[p]) (LocalPieceRing p β₂) Q) •
          (⊤ : Submodule (LocalPieceRing p β₂) (profiniteModulePiece p β₂ hβ₂ 𝓜)))) := by
  let eZ := profiniteModulePieceCongr p hβ₁ hβ₂ h 𝓜
  have hQ : ∀ x, eZ (Q • x) = Q • eZ x := fun x ↦ by
    induction x using profiniteModulePiece.induction_on with
    | tmul m r => rw [profiniteModulePiece.polyPadic_smul_tmul, profiniteModulePieceCongr_tmul,
        profiniteModulePieceCongr_tmul, profiniteModulePiece.polyPadic_smul_tmul, map_mul,
        localPieceRingCongr_algebraMap_polyPadic]
    | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]
  let S₁ : Submodule (LocalPieceRing p β₁) (profiniteModulePiece p β₁ hβ₁ 𝓜) :=
    (algebraMap (Polynomial ℤ_[p]) (LocalPieceRing p β₁) Q) • ⊤
  let S₂ : Submodule (LocalPieceRing p β₂) (profiniteModulePiece p β₂ hβ₂ 𝓜) :=
    (algebraMap (Polynomial ℤ_[p]) (LocalPieceRing p β₂) Q) • ⊤
  exact Submodule.Quotient.equiv (S₁.restrictScalars _) (S₂.restrictScalars _) eZ (by
    ext y; simp only [S₁, S₂, Submodule.mem_map, Submodule.restrictScalars_mem,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and, algebraMap_smul]
    exact ⟨fun ⟨_, ⟨x, rfl⟩, hy⟩ ↦ ⟨eZ x, by rw [← hy, ← hQ]; rfl⟩, fun ⟨x, hx⟩ ↦
      ⟨Q • eZ.symm x, ⟨eZ.symm x, rfl⟩, by change eZ _ = y; rw [hQ, eZ.apply_symm_apply, hx]⟩⟩)

private lemma profiniteConditionD2_piece_iff {n : ℕ} (p : Nat.Primes) (M : SymMatrix R̂ n)
    (a : let _ : Fact p.1.Prime := ⟨p.2⟩; ℤ_[p.1]) :
    let _ : Fact p.1.Prime := ⟨p.2⟩; let abar := PadicInt.toZMod a
    let β₀ : Polynomial ℤ := Polynomial.X - Polynomial.C (abar.val : ℤ)
    let N := profiniteModulePiece p.1 β₀ (Polynomial.monic_X_sub_C _) (matrixCoker M.1)
    (Nonempty ((N ⧸ ((p.1 : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) N))) ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p.1) ⧸ Ideal.span {(Polynomial.X - Polynomial.C abar) ^ 2})) ∧
    Nonempty ((N ⧸ ((algebraMap (Polynomial ℤ_[p.1]) (LocalPieceRing p.1 β₀)
        (Polynomial.X - Polynomial.C a)) • (⊤ : Submodule (LocalPieceRing p.1 β₀) N)))
      ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p.1) ⧸ Ideal.span {Polynomial.X - Polynomial.C abar}))) ↔
    LocalD2Pred p.1 (liftMonicPoly (linearMonicIrredPoly abar).1)
      (matrixCoker (profiniteSymPiMap n M ⟨p, linearMonicIrredPoly abar⟩).1) := by
  let _ : Fact p.1.Prime := ⟨p.2⟩; let abar := PadicInt.toZMod a
  let β₀ : Polynomial ℤ := Polynomial.X - Polynomial.C (abar.val : ℤ)
  let hβ₀ := Polynomial.monic_X_sub_C (abar.val : ℤ)
  let βₐ := liftMonicPoly (linearMonicIrredPoly abar).1
  let hβₐ := monic_liftMonicPoly (linearMonicIrredPoly abar).1
  have hβₐ_mod : βₐ.map (Int.castRingHom (ZMod p.1)) = Polynomial.X - Polynomial.C abar :=
    map_liftMonicPoly _ (linearMonicIrredPoly abar).2.1
  have hcongr : β₀.map (Int.castRingHom (ZMod p.1)) = βₐ.map (Int.castRingHom (ZMod p.1)) := by
    rw [hβₐ_mod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; simp
  have _ : Module.Finite (LocalPieceRing p.1 βₐ)
      (profiniteModulePiece p.1 βₐ hβₐ (matrixCoker M.1)) :=
    Module.Finite.equiv (profiniteModulePieceMatrixCokerEquiv p.1 βₐ hβₐ M.1).symm
  let eqP := quotSMulTopEquiv
    (profiniteModulePieceCongr p.1 hβ₀ hβₐ hcongr (matrixCoker M.1)) (p.1 : Polynomial ℤ)
  let eqPad := quotPolyPadicCongrEquiv p.1 hβ₀ hβₐ hcongr (𝓜 := matrixCoker M.1)
    (Polynomial.X - Polynomial.C a)
  refine Iff.trans ?_
    (localD2Pred_congr (profinitePiece_lift_equiv p (linearMonicIrredPoly abar) M))
  refine ⟨fun ⟨⟨fp⟩, ⟨fpad⟩⟩ ↦ ?_, fun ⟨⟨fp⟩, hβA⟩ ↦ ?_⟩
  · rw [← hβₐ_mod] at fp fpad
    exact ⟨⟨eqP.symm.trans fp⟩, (localPieceModLinearPadicIso_iff_modPolyIso p.1 a hβₐ_mod
      ⟨eqP.symm.trans fp⟩).mp ⟨eqPad.symm.trans fpad⟩⟩
  · obtain ⟨fpad⟩ := (localPieceModLinearPadicIso_iff_modPolyIso p.1 a hβₐ_mod ⟨fp⟩).mpr hβA
    rw [hβₐ_mod] at fp fpad; exact ⟨⟨eqP.trans fp⟩, ⟨eqPad.trans fpad⟩⟩

private lemma profiniteConditionD2_iff_exists_zmod {n : ℕ} (p : Nat.Primes) (M : SymMatrix R̂ n) :
    let _ : Fact p.1.Prime := ⟨p.2⟩
    ProfiniteConditionD2 p.1 (matrixCoker M.1) ↔
      ∃ a : ZMod p.1,
        LocalD2Pred p.1 (liftMonicPoly (linearMonicIrredPoly a).1)
          (matrixCoker (profiniteSymPiMap n M ⟨p, linearMonicIrredPoly a⟩).1) ∧
        ∀ β : MonicIrredPoly (ZMod p.1), β ≠ linearMonicIrredPoly a →
          ProfinitePieceDarkTea p.1 (liftMonicPoly β.1)
            (matrixCoker (profiniteSymPiMap n M ⟨p, β⟩).1) := by
  let _ : Fact p.1.Prime := ⟨p.2⟩
  refine ⟨fun ⟨a, hall, hp, hpad⟩ ↦ ⟨PadicInt.toZMod a,
      (profiniteConditionD2_piece_iff p M a).mp ⟨hp, hpad⟩, fun β hne ↦
      (darkTea_congr rfl (profinitePiece_lift_equiv p β M)).mp
        (hall (liftMonicPoly β.1) (monic_liftMonicPoly β.1) (irreducible_map_liftMonicPoly β)
          (by rw [map_liftMonicPoly β.1 β.2.1]; exact fun heq ↦ hne (Subtype.ext heq)))⟩,
    fun ⟨abar, hlin_d2, hall⟩ ↦ ?_⟩
  let a : ℤ_[p.1] := (abar.val : ℤ_[p.1])
  have ha_mod : PadicInt.toZMod a = abar := by
    change PadicInt.toZMod (abar.val : ℤ_[p.1]) = abar; rw [map_natCast, ZMod.natCast_zmod_val]
  obtain ⟨hp_a, hpad_a⟩ := (profiniteConditionD2_piece_iff p M a).mpr (ha_mod.symm ▸ hlin_d2)
  refine ⟨a, fun β hβ hirr hne ↦ ?_, hp_a, hpad_a⟩
  let βbar : MonicIrredPoly (ZMod p.1) := ⟨β.map (Int.castRingHom (ZMod p.1)), hβ.map _, hirr⟩
  exact (darkTea_congr (map_liftMonicPoly βbar.1 βbar.2.1).symm
    ((profiniteModulePieceCongr p.1 hβ (monic_liftMonicPoly βbar.1)
      (map_liftMonicPoly βbar.1 βbar.2.1).symm (matrixCoker M.1)).trans
      (profinitePiece_lift_equiv p βbar M))).mpr
    (hall βbar fun heq ↦ hne (ha_mod.symm ▸ congr_arg Subtype.val heq))

private lemma discD1FiberEvent_measurable_and_prob (p : Nat.Primes) (n : ℕ) :
    let _ : Fact p.1.Prime := ⟨p.2⟩
    MeasurableSet (discD1FiberEvent p n) ∧
      (Measure.infinitePi (fun β : MonicIrredPoly (ZMod p.1) ↦
          localPieceSymMeasure n ⟨p, β⟩)).real (discD1FiberEvent p n) =
        ∏' β : MonicIrredPoly (ZMod p.1), discDarkTeaProb p.1 n β := by
  let _ : Fact p.1.Prime := ⟨p.2⟩; have _ := countable_monicIrredPoly p
  let _ : ∀ β, IsProbabilityMeasure (localPieceSymMeasure n ⟨p, β⟩) :=
    fun β ↦ isProbabilityMeasure_localPieceSymMeasure n ⟨p, β⟩
  let P β : Set (SymMatrix (LocalPieceRingBorelAt ⟨p, β⟩) n) :=
    { M | ProfinitePieceDarkTea p.1 (liftMonicPoly β.1) (matrixCoker M.1) }
  have hP : ∀ β, MeasurableSet (P β) := fun β ↦ measurableSet_symMatrix_darkTea p.1
    (liftMonicPoly β.1) (monic_liftMonicPoly β.1) (irreducible_map_liftMonicPoly β) n
  exact ⟨(show discD1FiberEvent p n = Set.univ.pi P by ext ω; simp [discD1FiberEvent, P]) ▸
    MeasurableSet.univ_pi hP, infinitePi_real_forall _ hP⟩

private lemma disjoint_darkTea_localD2 (p : ℕ) [Fact p.Prime] (a : ZMod p)
    {N : Type*} [AddCommGroup N] [Module (Polynomial ℤ) N] :
    let βₐ := liftMonicPoly (linearMonicIrredPoly a).1
    ¬ (ProfinitePieceDarkTea p βₐ N ∧ LocalD2Pred p βₐ N) := by
  intro βₐ ⟨hD1, ⟨e2⟩, _⟩
  have hmap : βₐ.map (Int.castRingHom (ZMod p)) = Polynomial.X - Polynomial.C a :=
    map_liftMonicPoly (linearMonicIrredPoly a).1 (linearMonicIrredPoly a).2.1
  have hcard : ∀ k : ℕ, Nat.card (Polynomial (ZMod p) ⧸
      Ideal.span {(Polynomial.X - Polynomial.C a) ^ k}) = p ^ k := fun k ↦ by
    have hmon := Polynomial.monic_X_sub_C a
    rw [Nat.card_congr (polyQuotMonicLinearEquiv (hmon.pow k)).toEquiv, Nat.card_fun,
      Nat.card_fin, Nat.card_zmod, hmon.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  rw [hmap] at e2; rcases hD1 with hsub | h1
  · have h1 := @Nat.card_unique _ ⟨0⟩ (e2.toEquiv.subsingleton_congr.mp hsub); nlinarith [hcard 2]
  · obtain ⟨e1⟩ := h1; rw [hmap] at e1
    nlinarith [hcard 2, show Nat.card (Polynomial (ZMod p) ⧸
        Ideal.span {Polynomial.X - Polynomial.C a}) = p by simpa using hcard 1,
      Nat.card_congr (e2.symm.trans e1).toEquiv]

private lemma discD1OrD2FiberEvent_measurable_and_prob (p : Nat.Primes) (n : ℕ) :
    let _ : Fact p.1.Prime := ⟨p.2⟩
    MeasurableSet (discD1OrD2FiberEvent p n) ∧
      (Measure.infinitePi (fun β : MonicIrredPoly (ZMod p.1) ↦
          localPieceSymMeasure n ⟨p, β⟩)).real (discD1OrD2FiberEvent p n) =
        (∏' β : MonicIrredPoly (ZMod p.1), discDarkTeaProb p.1 n β) +
        ∑ a : ZMod p.1, discLocalD2Prob p.1 n a *
          ∏' (β : { β : MonicIrredPoly (ZMod p.1) // β.1 ≠ Polynomial.X - Polynomial.C a }),
            discDarkTeaProb p.1 n β.1 := by
  let _ : Fact p.1.Prime := ⟨p.2⟩; have _ := countable_monicIrredPoly p
  let _ : ∀ β, IsProbabilityMeasure (localPieceSymMeasure n ⟨p, β⟩) :=
    fun β ↦ isProbabilityMeasure_localPieceSymMeasure n ⟨p, β⟩
  let Pset β : Set (SymMatrix (LocalPieceRingBorelAt ⟨p, β⟩) n) :=
    { M | ProfinitePieceDarkTea p.1 (liftMonicPoly β.1) (matrixCoker M.1) }
  let Qset a : Set (SymMatrix (LocalPieceRingBorelAt ⟨p, linearMonicIrredPoly a⟩) n) :=
    { M | LocalD2Pred p.1 (liftMonicPoly (linearMonicIrredPoly a).1) (matrixCoker M.1) }
  obtain ⟨hmeas, hprob⟩ := infinitePi_real_all_or_unique
    (fun β : MonicIrredPoly (ZMod p.1) ↦ localPieceSymMeasure n ⟨p, β⟩)
    (idx := linearMonicIrredPoly (F := ZMod p.1)) (P := Pset) (Q := Qset)
    (fun _ _ hab ↦ Polynomial.C_injective (sub_right_inj.mp (congr_arg Subtype.val hab)))
    (fun β ↦ measurableSet_symMatrix_darkTea p.1 (liftMonicPoly β.1)
      (monic_liftMonicPoly β.1) (irreducible_map_liftMonicPoly β) n)
    (fun a ↦ (measurableSet_matrixCoker_d2_iso p.1 (liftMonicPoly (linearMonicIrredPoly a).1)
      (monic_liftMonicPoly _) (irreducible_map_liftMonicPoly _) n n).preimage
      measurable_subtype_coe)
    (fun a ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ disjoint_darkTea_localD2 p.1 a ⟨h1, h2⟩)
  refine ⟨hmeas, hprob.trans (congr_arg _ (Finset.sum_congr rfl fun a _ ↦ congr_arg _ ?_))⟩
  let eSub : { β : MonicIrredPoly (ZMod p.1) // β.1 ≠ Polynomial.X - Polynomial.C a } ≃
      { β : MonicIrredPoly (ZMod p.1) // β ≠ linearMonicIrredPoly a } :=
    Equiv.subtypeEquivRight fun _ ↦ by simp [Subtype.ext_iff]
  exact (eSub.tprod_eq (fun β ↦ (localPieceSymMeasure n ⟨p, β.1⟩).real (Pset β.1))).symm

private lemma symProfiniteDisc_forall_prob_eq (sP : Set Nat.Primes) (n : ℕ)
    (Ep : ∀ p : Nat.Primes,
      Set (∀ β : MonicIrredPoly (ZMod p.1), SymMatrix (LocalPieceRingBorelAt ⟨p, β⟩) n))
    (hEp : ∀ p ∈ sP, MeasurableSet (Ep p)) (P : ∀ (N : Type) [AddCommGroup N] [Module R̂ N], Prop)
    (hP : ∀ M : SymMatrix R̂ n, P (matrixCoker M.1) ↔
      ∀ p ∈ sP, (fun β : MonicIrredPoly (ZMod p.1) ↦ profiniteSymPiMap n M ⟨p, β⟩) ∈ Ep p) :
    (symMatrixMeasure (profiniteHaar (Polynomial ℤ)) n).real
        { M | P (matrixCoker (M.1 - (profiniteCharShift ℤ n).1)) } =
      ∏' p : sP, (Measure.infinitePi (fun β : MonicIrredPoly (ZMod p.1.1) ↦
        localPieceSymMeasure n ⟨p.1, β⟩)).real (Ep p.1) := by
  let _ : ∀ idx, IsProbabilityMeasure (localPieceSymMeasure n idx) :=
    isProbabilityMeasure_localPieceSymMeasure n
  have hpi : Measurable (profiniteSymPiMap n) := Measurable.of_eval fun idx ↦ Measurable.subtype_mk
    (Measurable.of_eval_matrix _ fun i j ↦
      ((measurable_pi_apply idx).comp continuous_profinitePolyBorelAlgEquiv.measurable).comp
        ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_subtype_coe))
  obtain ⟨hall_meas, hall_prob⟩ := primeIrred_infinitePi_real_forall_primes
    (localPieceSymMeasure n) sP hEp
  have hpre0 : { M : SymMatrix R̂ n | P (matrixCoker M.1) } = profiniteSymPiMap n ⁻¹'
      { ω | ∀ p ∈ sP, (fun β : MonicIrredPoly (ZMod p.1) ↦ ω ⟨p, β⟩) ∈ Ep p } := Set.ext hP
  have hmap : (symMatrixMeasure (profiniteHaar (Polynomial ℤ)) n).map (profiniteSymPiMap n) =
      Measure.infinitePi (localPieceSymMeasure n) := by
    let μAt (idx : PrimeIrredIdx) : Measure (LocalPieceRingBorelAt idx) :=
      let _ : Fact idx.1.1.Prime := ⟨idx.1.2⟩
      localPieceHaar idx.1.1 (liftMonicPoly idx.2.1) (monic_liftMonicPoly idx.2.1)
        (irreducible_map_liftMonicPoly idx.2)
    let _ : ∀ idx, IsProbabilityMeasure (μAt idx) := fun idx ↦
      let _ : Fact idx.1.1.Prime := ⟨idx.1.2⟩; inferInstance
    exact map_symMatrixPiMap_eq_infinitePi (profiniteHaar (Polynomial ℤ)) μAt
      continuous_profinitePolyBorelAlgEquiv.measurable map_profiniteHaar_poly_eq_infinitePi n
  rw [Measure.real, symMatrixMeasure_coker_charShift_eq ℤ n P (hpre0 ▸ hall_meas.preimage hpi),
    hpre0, ← Measure.map_apply hpi hall_meas, hmap, ← Measure.real_def, hall_prob]

private lemma symProfiniteDisc_single_prob_eq (p : Nat.Primes) (n : ℕ)
    (Ep : ∀ q : Nat.Primes,
      Set (∀ β : MonicIrredPoly (ZMod q.1), SymMatrix (LocalPieceRingBorelAt ⟨q, β⟩) n))
    (hEp : MeasurableSet (Ep p)) (P : ∀ (N : Type) [AddCommGroup N] [Module R̂ N], Prop)
    (hP : ∀ M : SymMatrix R̂ n, P (matrixCoker M.1) ↔
      (fun β : MonicIrredPoly (ZMod p.1) ↦ profiniteSymPiMap n M ⟨p, β⟩) ∈ Ep p) :
    (symMatrixMeasure (profiniteHaar (Polynomial ℤ)) n).real
        { M | P (matrixCoker (M.1 - (profiniteCharShift ℤ n).1)) } =
      (Measure.infinitePi (fun β : MonicIrredPoly (ZMod p.1) ↦
        localPieceSymMeasure n ⟨p, β⟩)).real (Ep p) := by
  rw [symProfiniteDisc_forall_prob_eq {p} n Ep (fun _ hq ↦ (Set.mem_singleton_iff.mp hq) ▸ hEp) P
      fun M ↦ ⟨fun h _ hq ↦ (Set.mem_singleton_iff.mp hq) ▸ (hP M).mp h,
        fun h ↦ (hP M).mpr (h p (Set.mem_singleton _))⟩,
    tprod_eq_prod (s := {⟨p, Set.mem_singleton p⟩}) fun q hq ↦
      absurd (Subtype.ext (Set.mem_singleton_iff.mp q.2)) (by simpa using hq)]
  exact Finset.prod_singleton _ _

private lemma symProfiniteDiscConditionD1_prob_eq (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (symMatrixMeasure (profiniteHaar (Polynomial ℤ)) n).real
        { M | ProfiniteConditionD1 p (matrixCoker (M.1 - (profiniteCharShift ℤ n).1)) } =
      ∏' β : MonicIrredPoly (ZMod p), discDarkTeaProb p n β :=
  (symProfiniteDisc_single_prob_eq ⟨p, Fact.out⟩ n (fun q ↦ discD1FiberEvent q n)
    (discD1FiberEvent_measurable_and_prob ⟨p, Fact.out⟩ n).1 (fun N _ _ ↦ ProfiniteConditionD1 p N)
    (profiniteConditionD1_iff_mem_fiberEvent ⟨p, Fact.out⟩)).trans
    (discD1FiberEvent_measurable_and_prob ⟨p, Fact.out⟩ n).2

private lemma symProfiniteDiscConditionD1OrD2_prob_eq (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (symMatrixMeasure (profiniteHaar (Polynomial ℤ)) n).real
        { M | ProfiniteConditionD1 p (matrixCoker (M.1 - (profiniteCharShift ℤ n).1)) ∨
          ProfiniteConditionD2 p (matrixCoker (M.1 - (profiniteCharShift ℤ n).1)) } =
      (∏' β : MonicIrredPoly (ZMod p), discDarkTeaProb p n β) +
      ∑ a : ZMod p, discLocalD2Prob p n a *
        ∏' (β : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a }),
          discDarkTeaProb p n β.1 :=
  (symProfiniteDisc_single_prob_eq ⟨p, Fact.out⟩ n (fun q ↦ discD1OrD2FiberEvent q n)
    (discD1OrD2FiberEvent_measurable_and_prob ⟨p, Fact.out⟩ n).1
    (fun N _ _ ↦ ProfiniteConditionD1 p N ∨ ProfiniteConditionD2 p N)
    (fun M ↦ or_congr (profiniteConditionD1_iff_mem_fiberEvent ⟨p, Fact.out⟩ M)
      (profiniteConditionD2_iff_exists_zmod ⟨p, Fact.out⟩ M))).trans
    (discD1OrD2FiberEvent_measurable_and_prob ⟨p, Fact.out⟩ n).2

private def oddPrimesEquivNeTwo :
    { p : Nat.Primes // Odd p.1 } ≃ { q : Nat.Primes // q ≠ ⟨2, Nat.prime_two⟩ } :=
  Equiv.subtypeEquivRight fun q ↦
    ⟨fun hodd h ↦ Nat.not_odd_iff_even.mpr even_two (by subst h; exact hodd),
      fun hne ↦ q.2.odd_of_ne_two fun h ↦ hne (Subtype.ext h)⟩

private lemma symProfiniteDiscConditionDStar_prob_eq (n : ℕ) :
    (symMatrixMeasure (profiniteHaar (Polynomial ℤ)) n).real
        { M | ProfiniteConditionDStar (matrixCoker (M.1 - (profiniteCharShift ℤ n).1)) } =
      (symMatrixMeasure (profiniteHaar (Polynomial ℤ)) n).real
          { M | ProfiniteConditionD1 2 (matrixCoker (M.1 - (profiniteCharShift ℤ n).1)) } *
        ∏' (p : { p : Nat.Primes // Odd p.1 }),
          let _ : Fact p.1.1.Prime := ⟨p.1.2⟩
          (symMatrixMeasure (profiniteHaar (Polynomial ℤ)) n).real
            { M | ProfiniteConditionD1 p.1.1 (matrixCoker (M.1 - (profiniteCharShift ℤ n).1)) ∨
              ProfiniteConditionD2 p.1.1 (matrixCoker (M.1 - (profiniteCharShift ℤ n).1)) } := by
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  let Ep : ∀ q : Nat.Primes,
      Set (∀ β : MonicIrredPoly (ZMod q.1), SymMatrix (LocalPieceRingBorelAt ⟨q, β⟩) n) :=
    fun q ↦ if q = p2 then discD1FiberEvent q n else discD1OrD2FiberEvent q n
  let a (q : Nat.Primes) : ℝ≥0∞ :=
    (Measure.infinitePi (fun β : MonicIrredPoly (ZMod q.1) ↦ localPieceSymMeasure n ⟨q, β⟩)) (Ep q)
  have hEp_meas : ∀ q ∈ (Set.univ : Set Nat.Primes), MeasurableSet (Ep q) := fun q _ ↦ by
    dsimp only [Ep]; split_ifs
    exacts [(discD1FiberEvent_measurable_and_prob q n).1,
      (discD1OrD2FiberEvent_measurable_and_prob q n).1]
  have hall := symProfiniteDisc_forall_prob_eq Set.univ n Ep hEp_meas
    (fun N _ _ ↦ ProfiniteConditionDStar N) fun M ↦ by
      simp only [Set.mem_univ, forall_true_left, profiniteConditionDStar_iff]
      refine ⟨fun ⟨h2, hodd⟩ q ↦ ?_, fun h ↦ ⟨?_, fun q hq hodd ↦ ?_⟩⟩
      · dsimp only [Ep]; split_ifs with hq
        · subst hq; exact (profiniteConditionD1_iff_mem_fiberEvent p2 M).mp h2
        · let _ : Fact q.1.Prime := ⟨q.2⟩
          exact (or_congr (profiniteConditionD1_iff_mem_fiberEvent q M)
            (profiniteConditionD2_iff_exists_zmod q M)).mp
            (hodd q.1 q.2 (q.2.odd_of_ne_two fun h ↦ hq (Subtype.ext h)))
      · have h2 := h p2; simp only [Ep, ite_true] at h2
        exact (profiniteConditionD1_iff_mem_fiberEvent p2 M).mpr h2
      · let qP : Nat.Primes := ⟨q, hq⟩; have hq_ne : qP ≠ p2 := (oddPrimesEquivNeTwo ⟨qP, hodd⟩).2
        have hq_mem := h qP; simp only [Ep, hq_ne, ite_false] at hq_mem
        let _ : Fact q.Prime := ⟨hq⟩
        exact (or_congr (profiniteConditionD1_iff_mem_fiberEvent qP M)
          (profiniteConditionD2_iff_exists_zmod qP M)).mpr hq_mem
  let _ : ∀ q β, IsProbabilityMeasure (localPieceSymMeasure n ⟨q, β⟩) :=
    fun q β ↦ isProbabilityMeasure_localPieceSymMeasure n ⟨q, β⟩
  have ha_le1 : ∀ q, a q ≤ 1 := fun _ ↦ prob_le_one
  have hsplit : (∏' q : (Set.univ : Set Nat.Primes), (a q.1).toReal) =
      (a p2).toReal * ∏' q : { q : Nat.Primes // q ≠ p2 }, (a q.1).toReal := by
    have hne : (∏' q, a q) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      ((ENNReal.tprod_eq_iInf_prod ha_le1).trans_le ((iInf_le _ ∅).trans_eq Finset.prod_empty))
    have hmult : Multipliable (fun q : Nat.Primes ↦ (a q).toReal) :=
      ⟨(∏' q, a q).toReal, ((ENNReal.tendsto_toReal hne).comp (ENNReal.tprod_eq_iInf_prod ha_le1 ▸
        tendsto_atTop_iInf fun _ _ h ↦ Finset.prod_le_prod_of_subset_of_le_one h fun q _ _ ↦
          ha_le1 q)).congr fun F ↦ ENNReal.toReal_prod (s := F) (f := a)⟩
    have huniv : (∏' q : (Set.univ : Set Nat.Primes), (a q.1).toReal) =
        ∏' q : Nat.Primes, (a q).toReal :=
      (Equiv.Set.univ Nat.Primes).tprod_eq (fun q : Nat.Primes ↦ (a q).toReal)
    rw [huniv]; by_cases h0 : (a p2).toReal = 0
    · rw [h0, zero_mul]
      exact (show HasProd (fun q : Nat.Primes ↦ (a q).toReal) 0 from tendsto_nhds_of_eventually_eq
        (by filter_upwards [Filter.eventually_ge_atTop ({p2} : Finset Nat.Primes)] with F hF
            exact Finset.prod_eq_zero (hF (Finset.mem_singleton_self p2)) h0)).tprod_eq
    · exact (mul_tprod_subtype_ne hmult h0).symm
  rw [hall]; change (∏' q : (Set.univ : Set Nat.Primes), (a q.1).toReal) = _
  rw [hsplit, ← oddPrimesEquivNeTwo.tprod_eq (fun q ↦ (a q.1).toReal)]
  refine congr_arg₂ (· * ·) ?_ (tprod_congr fun p ↦ ?_)
  · change (Measure.infinitePi _).real (Ep p2) = _; simp only [Ep, ite_true]
    rw [(discD1FiberEvent_measurable_and_prob p2 n).2, symProfiniteDiscConditionD1_prob_eq 2 n]
  · have hne : p.1 ≠ p2 := (oddPrimesEquivNeTwo p).2; let _ : Fact p.1.1.Prime := ⟨p.1.2⟩
    change (Measure.infinitePi (fun β : MonicIrredPoly (ZMod p.1.1) ↦
      localPieceSymMeasure n ⟨p.1, β⟩)).real (Ep p.1) = _
    simp only [Ep, hne, ite_false]
    rw [(discD1OrD2FiberEvent_measurable_and_prob p.1 n).2,
      symProfiniteDiscConditionD1OrD2_prob_eq p.1.1 n]

end ProfiniteFactorization

/-! ### Part 4: Limiting probabilities (Theorem 4.17) -/

private lemma one_fourth_le_tprod_symOdd {q : ℝ} (hq : 2 ≤ q) :
    1 / 4 ≤ ∏' i : ℕ, (1 - 1 / q ^ (2 * i + 1)) := by
  have hr : 1 / q ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  have hfun : (fun i : ℕ ↦ 1 / q ^ (2 * i + 1)) = fun i ↦ (1 / q) * (1 / q ^ 2) ^ i := by
    ext i; rw [_root_.one_div_pow, one_div_mul_one_div, ← pow_mul, ← pow_succ']
  have htsum : (∑' i : ℕ, 1 / q ^ (2 * i + 1)) ≤ 3 / 4 := by
    rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr]
    have hq2 : 1 / q ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have h3 : (1 - 1 / q ^ 2)⁻¹ ≤ 4 / 3 := by
      linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) (by linarith : 3 / 4 ≤ 1 - 1 / q ^ 2),
        show (3 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num]
    exact (mul_le_mul (one_div_le_one_div_of_le (by norm_num) hq) h3 (by positivity)
      (by norm_num)).trans (by norm_num)
  linarith [(tprod_one_sub_bounds (a := fun i ↦ 1 / q ^ (2 * i + 1)) (fun _ ↦ by positivity)
    (fun _ ↦ div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity))
    (hfun ▸ (summable_geometric_of_lt_one (by positivity) hr).mul_left (1 / q))).2.2]

private lemma one_fourth_le_discPieceLimit1 (p : ℕ) [Fact p.Prime]
    (β : MonicIrredPoly (ZMod p)) : 1 / 4 ≤ discPieceLimit1 p β := by
  have h0 : (0 : ℝ) ≤ 1 / (p : ℝ) ^ β.1.natDegree := by positivity
  rw [discPieceLimit1_def]
  nlinarith [one_fourth_le_tprod_symOdd (two_le_prime_pow_pos p β.2.2.natDegree_pos)]

private lemma one_eighth_div_sq_le_discPieceLimit2 (p : ℕ) [Fact p.Prime] :
    (1 / 8) * (1 / (p : ℝ) ^ 2) ≤ discPieceLimit2 p := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr (Fact.out : p.Prime).two_le
  have h1p : 1 / 2 ≤ 1 - 1 / (p : ℝ) := by linarith [one_div_le_one_div_of_le (by norm_num) hp2]
  have hfac : 1 / 8 ≤ (1 - 1 / (p : ℝ)) * ∏' i : ℕ, (1 - 1 / (p : ℝ) ^ (2 * i + 1)) := by
    nlinarith [one_fourth_le_tprod_symOdd hp2]
  rw [discPieceLimit2_def]
  have hm := mul_le_mul_of_nonneg_left hfac (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2)
  linarith [hm]

private lemma abs_discDarkTeaProb_sub_limit_le (p : ℕ) [Fact p.Prime]
    (β : MonicIrredPoly (ZMod p)) {n : ℕ} (hn : 1 ≤ n) :
    |discDarkTeaProb p n β - discPieceLimit1 p β| ≤ 6 / ((p : ℝ) ^ β.1.natDegree) ^ n := by
  have h := abs_symMatrix_darkTea_sub_limit_le p (liftMonicPoly β.1) (monic_liftMonicPoly β.1)
    (irreducible_map_liftMonicPoly β) hn
  rwa [natDegree_liftMonicPoly, ← discPieceLimit1_def p β] at h

private lemma abs_discLocalD2Prob_sub_limit_le (p : ℕ) [Fact p.Prime] (a : ZMod p)
    {n : ℕ} (hn : 1 ≤ n) :
    |discLocalD2Prob p n a - discPieceLimit2 p| ≤ 3 / (p : ℝ) ^ n := by
  have h := abs_symMatrix_d2_iso_sub_limit_le p (liftMonicPoly (linearMonicIrredPoly a).1)
    (monic_liftMonicPoly _) (irreducible_map_liftMonicPoly (linearMonicIrredPoly a)) hn
  rwa [natDegree_liftMonicPoly, natDegree_linearMonicIrredPoly, pow_one,
    ← discPieceLimit2_def p] at h

/-- Theorem 4.17, first limit (`thm: MainHaarDisc`, `eq:StormyCity`, `main.tex` line 1330): for
every fixed prime `p`, the probability that `matrixCoker (M - x I)` satisfies `\mathcal{D}_p^1`
converges as `n → ∞` to `discPrimeFactor1 p = (1 - 1/p) ∏_{i ≥ 1} (1 - 1/p^{2i})`. -/
theorem tendsto_symProfiniteDiscConditionD1 (p : ℕ) [Fact p.Prime] :
    Filter.Tendsto
      (fun n ↦ (symMatrixMeasure (profiniteHaar (Polynomial ℤ)) n).real
        { M | ProfiniteConditionD1 p (matrixCoker (M.1 - (profiniteCharShift ℤ n).1)) })
      Filter.atTop (𝓝 (discPrimeFactor1 p)) := by
  have ht := tendsto_tprod_monicIrredPoly p (P := discDarkTeaProb p) (c₁ := 1 / 4) (by norm_num)
    (one_fourth_le_discPieceLimit1 p) (multipliable_discPieceLimit1 p) (N₀ := 1) (C := 6)
    (by norm_num) (fun _ hn β ↦ abs_discDarkTeaProb_sub_limit_le p β hn)
  rw [tprod_discPieceLimit1 p, ← discPrimeFactor1_def p] at ht
  exact ht.congr fun n ↦ (symProfiniteDiscConditionD1_prob_eq p n).symm

/-- Theorem 4.17, second limit (`thm: MainHaarDisc`, `eq:FuzzyGut`, `main.tex` line 1331): for
every fixed prime `p`, the probability that `matrixCoker (M - x I)` satisfies
`\mathcal{D}_p^1 ∨ \mathcal{D}_p^2` converges as `n → ∞` to `discPrimeFactor2 p`. -/
theorem tendsto_symProfiniteDiscConditionD1OrD2 (p : ℕ) [Fact p.Prime] :
    Filter.Tendsto
      (fun n ↦ (symMatrixMeasure (profiniteHaar (Polynomial ℤ)) n).real
        { M | ProfiniteConditionD1 p (matrixCoker (M.1 - (profiniteCharShift ℤ n).1)) ∨
          ProfiniteConditionD2 p (matrixCoker (M.1 - (profiniteCharShift ℤ n).1)) })
      Filter.atTop (𝓝 (discPrimeFactor2 p)) := by
  have ht := tendsto_tprod_add_sum_monicIrredPoly p (P := discDarkTeaProb p)
    (Q := discLocalD2Prob p) (c₁ := 1 / 4) (by norm_num) (one_fourth_le_discPieceLimit1 p)
    (multipliable_discPieceLimit1 p) (N₀ := 1) (C := 6) (by norm_num)
    (fun _ hn β ↦ abs_discDarkTeaProb_sub_limit_le p β hn)
    (fun _ hn a ↦ (abs_discLocalD2Prob_sub_limit_le p a hn).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
  rw [tprod_add_sum_discPieceLimit p, ← discPrimeFactor2_def p] at ht
  exact ht.congr fun n ↦ (symProfiniteDiscConditionD1OrD2_prob_eq p n).symm

/-- Theorem 4.17, third limit (`thm: MainHaarDisc`, `eq:SillyKey`, `main.tex` line 1336): the
probability that `matrixCoker (M - x I)` satisfies `\mathcal{D}^*` converges as `n → ∞` to
`(6 / 7) * ∏' p : Nat.Primes, discPrimeFactor2 p.1`. -/
theorem tendsto_symProfiniteDiscConditionDStar :
    Filter.Tendsto
      (fun n ↦ (symMatrixMeasure (profiniteHaar (Polynomial ℤ)) n).real
        { M | ProfiniteConditionDStar (matrixCoker (M.1 - (profiniteCharShift ℤ n).1)) })
      Filter.atTop (𝓝 ((6 / 7 : ℝ) * ∏' p : Nat.Primes, discPrimeFactor2 p.1)) := by
  let PSet : Set Nat.Primes := { p : Nat.Primes | Odd p.1 }
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  obtain ⟨c₇, hc₇⟩ := exists_uniform_prime_tprod_add_sum_bounds
    (c₁ := 1 / 4) (C := 24) (by norm_num) (by norm_num) 2 2
  let W (n : ℕ) (p : Nat.Primes) : ℝ := let _ : Fact p.1.Prime := ⟨p.2⟩
    (symMatrixMeasure (profiniteHaar (Polynomial ℤ)) n).real
      { M | ProfiniteConditionD1 p.1 (matrixCoker (M.1 - (profiniteCharShift ℤ n).1)) ∨
        ProfiniteConditionD2 p.1 (matrixCoker (M.1 - (profiniteCharShift ℤ n).1)) }
  have hbound : ∀ ⦃n : ℕ⦄, c₇ + 1 < n → ∀ p : PSet,
      (1 - 1 / (p.1.1 : ℝ) ^ (n - c₇)) * discPrimeFactor2 p.1.1 ≤ W n p.1 ∧
        W n p.1 ≤ (1 + 1 / (p.1.1 : ℝ) ^ (n - c₇)) * discPrimeFactor2 p.1.1 := by
    intro n hn p; let _ : Fact p.1.1.Prime := ⟨p.1.2⟩
    have hstep := hc₇ p.1.1 (P := discDarkTeaProb p.1.1) (Q := discLocalD2Prob p.1.1)
      (one_fourth_le_discPieceLimit1 p.1.1) (multipliable_discPieceLimit1 p.1.1)
      (fun _ ↦ le_trans (by positivity) (one_eighth_div_sq_le_discPieceLimit2 p.1.1))
      (fun m hm β ↦ (abs_discDarkTeaProb_sub_limit_le p.1.1 β (by omega)).trans
        (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
      (fun m hm a ↦ (abs_discLocalD2Prob_sub_limit_le p.1.1 a (by omega)).trans
        ((show 3 / (p.1.1 : ℝ) ^ m = (24 / (p.1.1 : ℝ) ^ (m - 2)) *
            ((1 / 8) * (1 / (p.1.1 : ℝ) ^ 2)) by
          rw [show (p.1.1 : ℝ) ^ m = (p.1.1 : ℝ) ^ (m - 2) * (p.1.1 : ℝ) ^ 2 by
            rw [← pow_add, Nat.sub_add_cancel hm]]; ring) ▸
          mul_le_mul_of_nonneg_left (one_eighth_div_sq_le_discPieceLimit2 p.1.1) (by positivity)))
      hn
    rwa [tprod_add_sum_discPieceLimit p.1.1, ← discPrimeFactor2_def p.1.1,
      ← symProfiniteDiscConditionD1OrD2_prob_eq p.1.1 n] at hstep
  have h2_ne : discPrimeFactor2 p2.1 ≠ 0 := by linarith [(discPrimeFactor2_bounds p2.2.two_le).1]
  have ht_mul := (tendsto_symProfiniteDiscConditionD1 2).mul
    (tendsto_tprod_primes_of_uniform_rel_bounds PSet (W := W)
      (W_inf := fun p ↦ discPrimeFactor2 p.1) (c₀ := 1 / 4) (by norm_num)
      (fun p ↦ (discPrimeFactor2_bounds p.1.2.two_le).1)
      (oddPrimesEquivNeTwo.multipliable_iff.mpr
        (multipliable_subtype_ne multipliable_discPrimeFactor2 h2_ne)) c₇ hbound)
  have hlim_eq : discPrimeFactor1 2 * (∏' p : PSet, discPrimeFactor2 p.1.1) =
      (6 / 7 : ℝ) * ∏' p : Nat.Primes, discPrimeFactor2 p.1 := by
    have heq : (∏' p : PSet, discPrimeFactor2 p.1.1) =
        ∏' q : { q : Nat.Primes // q ≠ p2 }, discPrimeFactor2 q.1.1 :=
      oddPrimesEquivNeTwo.tprod_eq (fun q ↦ discPrimeFactor2 q.1.1)
    rw [heq, ← six_sevenths_mul_discPrimeFactor2_two, mul_assoc,
      mul_tprod_subtype_ne multipliable_discPrimeFactor2 h2_ne]
  rw [hlim_eq] at ht_mul; exact ht_mul.congr fun n ↦ (symProfiniteDiscConditionDStar_prob_eq n).symm

end Papers.arxiv_2603_26932

end
