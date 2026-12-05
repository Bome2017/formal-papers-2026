module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rondelli, "Z-Sigil: A Public-Key
   Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys",
   arXiv:2609.38668 (v1), https://arxiv.org/abs/2609.38668. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38668.Scheme

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Decisional Module-LWE Distributions and Distinguishing Advantage (`arXiv:2609.38668v1`)

Formalizes Definition 8.1 (`\label{def:mlwe}`) and the row-projection monotonicity remark
(`\varepsilon_2 \le \varepsilon_3`, Section 8, line 751) of Andrea Rondelli, *"Z-Sigil: A
Public-Key Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys"*
(`arXiv:2609.38668v1`), together with finite-PMF distinguishing-advantage combinators shared by
the chained IND-CPA reduction and the fixed-index membership analysis.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2609.38668»`.

* `pmfAcceptProb`, `pmfDistAdv`, `pmfDistAdv_triangle`, `pmfDistAdv_bind`, `pmfDistAdv_map`,
  `uniformPMF_map_equiv`, `finPiPMF_uniformPMF`, `finPiPMF_map_castLE`:
  real acceptance probabilities, distinguishing advantage between `PMF`s, and uniform/product
  equivalences.
* `MlweSample`, `mlweRealPMF`, `mlweUniformPMF`, `mlweUniformPMF_eq_uniformPMF`:
  real `(M, M r + h)` and uniform `(M, z)` Module-LWE sample distributions over `NegacyclicRing`.
* `mlweDistAdv`, `mlweAdv`, `mlweDistAdv_le_mlweAdv`:
  single-distinguisher Module-LWE advantage and distinguisher-family supremum (`\label{def:mlwe}`).
* `projMlweSample`, `projMlweDist`, `mlweDistAdv_projMlweDist`, `mlweAdv_mono_rows`,
  `mlweAdv_two_le_three`:
  row-prefix projection preserving real and uniform Module-LWE laws and yielding
  `\varepsilon_{m, k} \le \varepsilon_{m', k}` for `m \le m'` (`\varepsilon_2 \le \varepsilon_3`).

## Source correspondence

* Section 8 (`\label{sec:security}`), Definition 8.1 (`\label{def:mlwe}`, lines 743–751):
  `MlweSample`, `mlweRealPMF`, `mlweUniformPMF`, `mlweDistAdv`, `mlweAdv`, `projMlweSample`,
  `projMlweDist`, `mlweDistAdv_projMlweDist`, `mlweAdv_mono_rows`, `mlweAdv_two_le_three`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2609_38668

/-! ### Finite-PMF acceptance probabilities and distinguishing advantage -/

section PmfCombinators

/-- Real acceptance probability `(P true).toReal ∈ [0, 1]` of a Boolean `PMF`. -/
def pmfAcceptProb (P : PMF Bool) : ℝ := (P true).toReal

/-- Definitional expansion of `pmfAcceptProb`. -/
theorem pmfAcceptProb_def (P : PMF Bool) : pmfAcceptProb P = (P true).toReal := by rfl

/-- Acceptance probability of `PMF.pure b`. -/
@[simp] theorem pmfAcceptProb_pure (b : Bool) :
    pmfAcceptProb (PMF.pure b) = if b then 1 else 0 := by
  rw [pmfAcceptProb_def, PMF.pure_apply]; cases b <;> simp

/-- Every acceptance probability lies in `[0, 1]`. -/
theorem pmfAcceptProb_mem_Icc (P : PMF Bool) :
    0 ≤ pmfAcceptProb P ∧ pmfAcceptProb P ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  rw [pmfAcceptProb_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one P true)

/-- Acceptance probability of `P.bind D` on a finite domain as a finite sum. -/
theorem pmfAcceptProb_bind_fintype {α : Type*} [Fintype α] (P : PMF α) (D : α → PMF Bool) :
    pmfAcceptProb (P.bind D) = ∑ x : α, (P x).toReal * pmfAcceptProb (D x) := by
  rw [pmfAcceptProb_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top P x)
      (PMF.apply_ne_top (D x) true))]
  exact Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_mul

/-- Acceptance probability when averaging over `uniformPMF α`. -/
theorem pmfAcceptProb_uniformPMF_bind {α : Type*} [Fintype α] [Nonempty α] (D : α → PMF Bool) :
    pmfAcceptProb ((uniformPMF α).bind D) =
      (Fintype.card α : ℝ)⁻¹ * ∑ x : α, pmfAcceptProb (D x) := by
  rw [pmfAcceptProb_bind_fintype]
  simp_rw [toReal_uniformPMF_apply, ← Finset.mul_sum]

/-- Distinguishing advantage `|Pr[D(P) = true] - Pr[D(Q) = true]|` of `D : α → PMF Bool`. -/
def pmfDistAdv {α : Type*} (P Q : PMF α) (D : α → PMF Bool) : ℝ :=
  |pmfAcceptProb (P.bind D) - pmfAcceptProb (Q.bind D)|

/-- Definitional expansion of `pmfDistAdv`. -/
theorem pmfDistAdv_def {α : Type*} (P Q : PMF α) (D : α → PMF Bool) :
    pmfDistAdv P Q D = |pmfAcceptProb (P.bind D) - pmfAcceptProb (Q.bind D)| := by rfl

/-- Distinguishing advantage is nonnegative. -/
theorem pmfDistAdv_nonneg {α : Type*} (P Q : PMF α) (D : α → PMF Bool) :
    0 ≤ pmfDistAdv P Q D := abs_nonneg _

/-- Distinguishing advantage of identical distributions is zero. -/
@[simp] theorem pmfDistAdv_self {α : Type*} (P : PMF α) (D : α → PMF Bool) :
    pmfDistAdv P P D = 0 := by simp [pmfDistAdv_def]

/-- Symmetry of `pmfDistAdv`. -/
theorem pmfDistAdv_comm {α : Type*} (P Q : PMF α) (D : α → PMF Bool) :
    pmfDistAdv P Q D = pmfDistAdv Q P D := abs_sub_comm _ _

/-- Triangle inequality for `pmfDistAdv`. -/
theorem pmfDistAdv_triangle {α : Type*} (P Q R : PMF α) (D : α → PMF Bool) :
    pmfDistAdv P R D ≤ pmfDistAdv P Q D + pmfDistAdv Q R D :=
  abs_sub_le _ (pmfAcceptProb (Q.bind D)) _

/-- Every distinguishing advantage is at most `1`. -/
theorem pmfDistAdv_le_one {α : Type*} (P Q : PMF α) (D : α → PMF Bool) :
    pmfDistAdv P Q D ≤ 1 := by
  have hP := pmfAcceptProb_mem_Icc (P.bind D)
  have hQ := pmfAcceptProb_mem_Icc (Q.bind D)
  rw [pmfDistAdv_def, abs_le]; constructor <;> linarith

/-- Upper-bounding one acceptance probability by another plus `pmfDistAdv`. -/
theorem pmfAcceptProb_le_add_pmfDistAdv {α : Type*} (P Q : PMF α) (D : α → PMF Bool) :
    pmfAcceptProb (P.bind D) ≤ pmfAcceptProb (Q.bind D) + pmfDistAdv P Q D := by
  have h := le_abs_self (pmfAcceptProb (P.bind D) - pmfAcceptProb (Q.bind D))
  rw [pmfDistAdv_def]; linarith

/-- Associativity of `pmfDistAdv` under `PMF.bind`. -/
theorem pmfDistAdv_bind {α β : Type*} (P Q : PMF α) (K : α → PMF β) (D : β → PMF Bool) :
    pmfDistAdv (P.bind K) (Q.bind K) D = pmfDistAdv P Q (fun x ↦ (K x).bind D) := by
  simp only [pmfDistAdv_def, PMF.bind_bind]

/-- Functoriality of `pmfDistAdv` under `PMF.map`. -/
theorem pmfDistAdv_map {α β : Type*} (P Q : PMF α) (f : α → β) (D : β → PMF Bool) :
    pmfDistAdv (P.map f) (Q.map f) D = pmfDistAdv P Q (fun x ↦ D (f x)) := by
  simp only [pmfDistAdv_def, PMF.bind_map]; rfl

/-- Pushforward of `uniformPMF` along an equivalence is `uniformPMF`. -/
theorem uniformPMF_map_equiv {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) : (uniformPMF α).map e = uniformPMF β := by
  classical
  ext y
  rw [PMF.map_apply, uniformPMF_apply, tsum_eq_single (e.symm y)]
  · simp [Fintype.card_congr e]
  · intro x hx; simp [show y ≠ e x from fun h ↦ hx (by rw [h]; simp)]

/-- Independent product of `uniformPMF`s on `Fin k → α` equals `uniformPMF (Fin k → α)`. -/
theorem finPiPMF_uniformPMF (α : Type*) [Fintype α] [Nonempty α] (k : ℕ) :
    finPiPMF (fun _ : Fin k ↦ uniformPMF α) = uniformPMF (Fin k → α) := by
  ext f
  rw [finPiPMF_apply, uniformPMF_apply]
  simp [Finset.prod_const, ENNReal.inv_pow]

/-- Independent product of two `uniformPMF`s equals `uniformPMF (α × β)`. -/
theorem uniformPMF_bind_map_prod (α β : Type*) [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    ((uniformPMF α).bind fun a ↦ (uniformPMF β).map fun b ↦ (a, b)) = uniformPMF (α × β) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.bind_apply, uniformPMF_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp [Fintype.card_prod, ENNReal.mul_inv]
    · intro b' hb'; simp [hb'.symm]
  · intro a' ha'
    rw [PMF.map_apply]
    refine mul_eq_zero_of_right _ ((tsum_congr fun b' ↦ ?_).trans tsum_zero)
    simp [show (a, b) ≠ (a', b') from fun h ↦ ha' (Prod.ext_iff.mp h).1.symm]

/-- Dropping the last coordinate via `Fin.init` commutes with `finPiPMF`. -/
theorem finPiPMF_map_init {α : Type*} {m : ℕ} (p : Fin (m + 1) → PMF α) :
    (finPiPMF p).map Fin.init = finPiPMF (fun i ↦ p i.castSucc) := by
  classical
  ext g
  rw [PMF.map_apply, finPiPMF_apply]
  let e : (α × (Fin m → α)) ≃ (Fin (m + 1) → α) := Fin.snocEquiv fun _ ↦ α
  rw [← e.tsum_eq, tsum_prod']
  refine (tsum_congr fun x ↦ ?_).trans
    (by rw [ENNReal.tsum_mul_left, PMF.tsum_coe (p (Fin.last m)), mul_one])
  refine (tsum_congr fun g' ↦ ?_).trans
    (tsum_ite_eq g (fun _ ↦ (∏ i : Fin m, p i.castSucc (g i)) * p (Fin.last m) x))
  have he : e (x, g') = Fin.snoc g' x := rfl
  rw [he, Fin.init_snoc]
  by_cases h : g' = g
  · subst h
    simp only [↓reduceIte, finPiPMF_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last]
  · simp [h, Ne.symm h]

private lemma finPiPMF_map_castLE_add {α : Type*} (m : ℕ) :
    ∀ (d : ℕ) (hm : m ≤ m + d) (p : Fin (m + d) → PMF α),
      (finPiPMF p).map (fun f i ↦ f (Fin.castLE hm i)) =
        finPiPMF (fun i ↦ p (Fin.castLE hm i))
  | 0, hm, p => by
    have hid : (fun (f : Fin (m + 0) → α) (i : Fin m) ↦ f (Fin.castLE hm i)) = id := by
      ext f i; rfl
    rw [hid, PMF.map_id]; rfl
  | d + 1, hm, p => by
    have hcomp : (fun (f : Fin (m + (d + 1)) → α) (i : Fin m) ↦ f (Fin.castLE hm i)) =
        (fun (g : Fin (m + d) → α) (i : Fin m) ↦ g (Fin.castLE (Nat.le_add_right m d) i)) ∘
          Fin.init := by ext f i; rfl
    rw [hcomp, ← PMF.map_comp, finPiPMF_map_init]
    exact finPiPMF_map_castLE_add m d (Nat.le_add_right m d) (fun i ↦ p i.castSucc)

/-- Projecting `finPiPMF` along `Fin.castLE hm` restricts to the first `m` coordinates. -/
theorem finPiPMF_map_castLE {α : Type*} {m m' : ℕ} (hm : m ≤ m') (p : Fin m' → PMF α) :
    (finPiPMF p).map (fun f i ↦ f (Fin.castLE hm i)) =
      finPiPMF (fun i ↦ p (Fin.castLE hm i)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact finPiPMF_map_castLE_add m d hm p

end PmfCombinators

/-! ### Definition 8.1: Decisional Module-LWE and row-projection monotonicity -/

section ModuleLweDef

/-- Sample space `R_q^{m × k} × R_q^m` of `(m, k)`-Module-LWE (`\label{def:mlwe}`). -/
abbrev MlweSample (q n m k : ℕ) : Type :=
  Matrix (Fin m) (Fin k) (NegacyclicRing q n) × (Fin m → NegacyclicRing q n)

/-- Real `(m, k)`-Module-LWE distribution `(M, M r + h)` with uniform `M ∈ R_q^{m × k}` and
independent `CBD_η` vectors `r ∈ R^k`, `h ∈ R^m` (`\label{def:mlwe}`). -/
def mlweRealPMF (q n m k η : ℕ) [NeZero q] [NeZero n] : PMF (MlweSample q n m k) :=
  let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  (uniformPMF (Matrix (Fin m) (Fin k) (NegacyclicRing q n))).bind fun M ↦
    (cbdVecPMF n k η hn).bind fun r ↦
      (cbdVecPMF n m η hn).map fun h ↦
        (M, M *ᵥ redModqVec q n r + redModqVec q n h)

/-- Definitional expansion of `mlweRealPMF`. -/
theorem mlweRealPMF_def (q n m k η : ℕ) [NeZero q] [NeZero n] :
    mlweRealPMF q n m k η =
      let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
      (uniformPMF (Matrix (Fin m) (Fin k) (NegacyclicRing q n))).bind fun M ↦
        (cbdVecPMF n k η hn).bind fun r ↦
          (cbdVecPMF n m η hn).map fun h ↦
            (M, M *ᵥ redModqVec q n r + redModqVec q n h) := by rfl

/-- Uniform `(m, k)`-Module-LWE distribution `(M, z)` with independent uniform `M` and `z`
(`\label{def:mlwe}`). -/
def mlweUniformPMF (q n m k : ℕ) [NeZero q] [NeZero n] : PMF (MlweSample q n m k) :=
  (uniformPMF (Matrix (Fin m) (Fin k) (NegacyclicRing q n))).bind fun M ↦
    (uniformPMF (Fin m → NegacyclicRing q n)).map fun z ↦ (M, z)

/-- Definitional expansion of `mlweUniformPMF`. -/
theorem mlweUniformPMF_def (q n m k : ℕ) [NeZero q] [NeZero n] :
    mlweUniformPMF q n m k =
      (uniformPMF (Matrix (Fin m) (Fin k) (NegacyclicRing q n))).bind fun M ↦
        (uniformPMF (Fin m → NegacyclicRing q n)).map fun z ↦ (M, z) := by rfl

/-- `mlweUniformPMF q n m k` coincides with `uniformPMF (MlweSample q n m k)`. -/
theorem mlweUniformPMF_eq_uniformPMF (q n m k : ℕ) [NeZero q] [NeZero n] :
    mlweUniformPMF q n m k = uniformPMF (MlweSample q n m k) :=
  uniformPMF_bind_map_prod _ _

/-- Single-distinguisher decisional `(m, k)`-Module-LWE advantage (`\label{def:mlwe}`). -/
def mlweDistAdv (q n m k η : ℕ) [NeZero q] [NeZero n]
    (D : MlweSample q n m k → PMF Bool) : ℝ :=
  pmfDistAdv (mlweRealPMF q n m k η) (mlweUniformPMF q n m k) D

/-- Definitional expansion of `mlweDistAdv`. -/
theorem mlweDistAdv_def (q n m k η : ℕ) [NeZero q] [NeZero n]
    (D : MlweSample q n m k → PMF Bool) :
    mlweDistAdv q n m k η D =
      pmfDistAdv (mlweRealPMF q n m k η) (mlweUniformPMF q n m k) D := by rfl

/-- `mlweDistAdv` is nonnegative and at most `1`. -/
theorem mlweDistAdv_mem_Icc (q n m k η : ℕ) [NeZero q] [NeZero n]
    (D : MlweSample q n m k → PMF Bool) :
    0 ≤ mlweDistAdv q n m k η D ∧ mlweDistAdv q n m k η D ≤ 1 :=
  ⟨pmfDistAdv_nonneg _ _ D, pmfDistAdv_le_one _ _ D⟩

/-- Supremum `ε_{m, k}` of `mlweDistAdv` over a distinguisher family `𝒟` (`\label{def:mlwe}`),
with `0` adjoined so the set is unconditionally nonempty and bounded in `[0, 1]`. -/
def mlweAdv (q n m k η : ℕ) [NeZero q] [NeZero n]
    (𝒟 : Set (MlweSample q n m k → PMF Bool)) : ℝ :=
  sSup (insert 0 (mlweDistAdv q n m k η '' 𝒟))

/-- Definitional expansion of `mlweAdv`. -/
theorem mlweAdv_def (q n m k η : ℕ) [NeZero q] [NeZero n]
    (𝒟 : Set (MlweSample q n m k → PMF Bool)) :
    mlweAdv q n m k η 𝒟 = sSup (insert 0 (mlweDistAdv q n m k η '' 𝒟)) := by rfl

private lemma bddAbove_insert_mlweDistAdv (q n m k η : ℕ) [NeZero q] [NeZero n]
    (𝒟 : Set (MlweSample q n m k → PMF Bool)) :
    BddAbove (insert (0 : ℝ) (mlweDistAdv q n m k η '' 𝒟)) := by
  refine ⟨1, ?_⟩
  rintro x (rfl | ⟨D, _, rfl⟩)
  · exact zero_le_one
  · exact (mlweDistAdv_mem_Icc q n m k η D).2

/-- `mlweAdv` is nonnegative. -/
theorem mlweAdv_nonneg (q n m k η : ℕ) [NeZero q] [NeZero n]
    (𝒟 : Set (MlweSample q n m k → PMF Bool)) :
    0 ≤ mlweAdv q n m k η 𝒟 :=
  le_csSup (bddAbove_insert_mlweDistAdv q n m k η 𝒟) (Set.mem_insert 0 _)

/-- Every distinguisher `D ∈ 𝒟` has advantage at most `mlweAdv q n m k η 𝒟`. -/
theorem mlweDistAdv_le_mlweAdv (q n m k η : ℕ) [NeZero q] [NeZero n]
    {𝒟 : Set (MlweSample q n m k → PMF Bool)} {D : MlweSample q n m k → PMF Bool}
    (hD : D ∈ 𝒟) : mlweDistAdv q n m k η D ≤ mlweAdv q n m k η 𝒟 :=
  le_csSup (bddAbove_insert_mlweDistAdv q n m k η 𝒟) (Set.mem_insert_of_mem 0 ⟨D, hD, rfl⟩)

/-- Characterization of upper bounds on `mlweAdv`. -/
theorem mlweAdv_le_iff (q n m k η : ℕ) [NeZero q] [NeZero n]
    (𝒟 : Set (MlweSample q n m k → PMF Bool)) {B : ℝ} (hB : 0 ≤ B) :
    mlweAdv q n m k η 𝒟 ≤ B ↔ ∀ D ∈ 𝒟, mlweDistAdv q n m k η D ≤ B := by
  rw [mlweAdv_def, csSup_le_iff (bddAbove_insert_mlweDistAdv q n m k η 𝒟)
    (Set.insert_nonempty 0 _)]
  refine ⟨fun h D hD ↦ h _ (Set.mem_insert_of_mem 0 ⟨D, hD, rfl⟩), ?_⟩
  rintro h x (rfl | ⟨D, hD, rfl⟩)
  · exact hB
  · exact h D hD

/-- Restrict an `m'`-row Module-LWE sample to its first `m` rows (`m ≤ m'`). -/
def projMlweSample {q n m m' k : ℕ} (hm : m ≤ m') (s : MlweSample q n m' k) :
    MlweSample q n m k :=
  (s.1.submatrix (Fin.castLE hm) id, fun i ↦ s.2 (Fin.castLE hm i))

/-- Lift an `m`-row distinguisher to `m' ≥ m` rows by projecting to the first `m` rows. -/
def projMlweDist {q n m m' k : ℕ} (hm : m ≤ m')
    (D : MlweSample q n m k → PMF Bool) : MlweSample q n m' k → PMF Bool :=
  fun s ↦ D (projMlweSample hm s)

private lemma uniformMatrix_map_submatrix (q n : ℕ) [NeZero q] [NeZero n] {m m' k : ℕ}
    (hm : m ≤ m') :
    (uniformPMF (Matrix (Fin m') (Fin k) (NegacyclicRing q n))).map
        (fun M : Matrix (Fin m') (Fin k) (NegacyclicRing q n) ↦ M.submatrix (Fin.castLE hm) id) =
      uniformPMF (Matrix (Fin m) (Fin k) (NegacyclicRing q n)) := by
  let rowType := Fin k → NegacyclicRing q n
  let toFunMat : ∀ r, (Fin r → rowType) ≃ Matrix (Fin r) (Fin k) (NegacyclicRing q n) :=
    fun _ ↦ Matrix.of
  have h1 : uniformPMF (Matrix (Fin m') (Fin k) (NegacyclicRing q n)) =
      (finPiPMF fun _ : Fin m' ↦ uniformPMF rowType).map (toFunMat m') := by
    rw [finPiPMF_uniformPMF, uniformPMF_map_equiv]
  have h2 : uniformPMF (Matrix (Fin m) (Fin k) (NegacyclicRing q n)) =
      (finPiPMF fun _ : Fin m ↦ uniformPMF rowType).map (toFunMat m) := by
    rw [finPiPMF_uniformPMF, uniformPMF_map_equiv]
  rw [h1, h2, PMF.map_comp, ← finPiPMF_map_castLE hm (fun _ : Fin m' ↦ uniformPMF rowType),
    PMF.map_comp]
  rfl

private lemma cbdVecPMF_map_castLE (n η : ℕ) (hn : 1 ≤ n) {m m' : ℕ} (hm : m ≤ m') :
    (cbdVecPMF n m' η hn).map (fun h i ↦ h (Fin.castLE hm i)) = cbdVecPMF n m η hn :=
  finPiPMF_map_castLE hm (fun _ : Fin m' ↦ cbdPolyPMF n η hn)

/-- Projecting `mlweRealPMF q n m' k η` to its first `m ≤ m'` rows yields `mlweRealPMF`. -/
theorem mlweRealPMF_map_projMlweSample (q n : ℕ) [NeZero q] [NeZero n] {m m' k η : ℕ}
    (hm : m ≤ m') :
    (mlweRealPMF q n m' k η).map (projMlweSample hm) = mlweRealPMF q n m k η := by
  let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  rw [mlweRealPMF_def, mlweRealPMF_def, ← uniformMatrix_map_submatrix q n hm, PMF.bind_map,
    PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun M ↦ ?_)
  rw [PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun r ↦ ?_)
  dsimp only [Function.comp_def]
  rw [← cbdVecPMF_map_castLE n η hn hm, PMF.map_comp, PMF.map_comp]
  refine congrArg (fun f ↦ (cbdVecPMF n m' η hn).map f) (funext fun h ↦ ?_)
  simp only [Function.comp_apply, projMlweSample, Prod.mk.injEq, true_and]
  ext i; simp [Matrix.mulVec, dotProduct]

/-- Projecting `mlweUniformPMF q n m' k` to its first `m ≤ m'` rows yields `mlweUniformPMF`. -/
theorem mlweUniformPMF_map_projMlweSample (q n : ℕ) [NeZero q] [NeZero n] {m m' k : ℕ}
    (hm : m ≤ m') :
    (mlweUniformPMF q n m' k).map (projMlweSample hm) = mlweUniformPMF q n m k := by
  have hz : (uniformPMF (Fin m' → NegacyclicRing q n)).map (fun z i ↦ z (Fin.castLE hm i)) =
      uniformPMF (Fin m → NegacyclicRing q n) := by
    rw [← finPiPMF_uniformPMF _ m', ← finPiPMF_uniformPMF _ m]
    exact finPiPMF_map_castLE hm _
  rw [mlweUniformPMF_def, mlweUniformPMF_def, ← uniformMatrix_map_submatrix q n hm,
    PMF.bind_map, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun M ↦ ?_)
  dsimp only [Function.comp_def]
  rw [← hz, PMF.map_comp, PMF.map_comp]
  rfl

/-- Lifting an `m`-row distinguisher to `m' ≥ m` rows preserves its exact Module-LWE advantage
(Section 8, line 751). -/
@[simp] theorem mlweDistAdv_projMlweDist (q n : ℕ) [NeZero q] [NeZero n] {m m' k η : ℕ}
    (hm : m ≤ m') (D : MlweSample q n m k → PMF Bool) :
    mlweDistAdv q n m' k η (projMlweDist hm D) = mlweDistAdv q n m k η D := by
  rw [mlweDistAdv_def, mlweDistAdv_def, ← mlweRealPMF_map_projMlweSample q n hm,
    ← mlweUniformPMF_map_projMlweSample q n hm, pmfDistAdv_map]; rfl

/-- Row-count monotonicity of `mlweAdv`: if `𝒟₁` projects into `𝒟₂` for `m ≤ m'`, then
`mlweAdv q n m k η 𝒟₁ ≤ mlweAdv q n m' k η 𝒟₂`. -/
theorem mlweAdv_mono_rows (q n : ℕ) [NeZero q] [NeZero n] {m m' k η : ℕ} (hm : m ≤ m')
    {𝒟₁ : Set (MlweSample q n m k → PMF Bool)} {𝒟₂ : Set (MlweSample q n m' k → PMF Bool)}
    (hproj : ∀ D ∈ 𝒟₁, projMlweDist hm D ∈ 𝒟₂) :
    mlweAdv q n m k η 𝒟₁ ≤ mlweAdv q n m' k η 𝒟₂ := by
  rw [mlweAdv_le_iff _ _ _ _ _ _ (mlweAdv_nonneg q n m' k η 𝒟₂)]
  intro D hD
  rw [← mlweDistAdv_projMlweDist q n hm D]
  exact mlweDistAdv_le_mlweAdv q n m' k η (hproj D hD)

/-- Specialization to `m = k + 1` and `m' = k + T` for `1 ≤ T`: `ε₂ ≤ ε₃` (Section 8, line 751). -/
theorem mlweAdv_two_le_three (q n k T η : ℕ) [NeZero q] [NeZero n] (hT : 1 ≤ T)
    {𝒟₂ : Set (MlweSample q n (k + 1) k → PMF Bool)}
    {𝒟₃ : Set (MlweSample q n (k + T) k → PMF Bool)}
    (hproj : ∀ D ∈ 𝒟₂, projMlweDist (Nat.add_le_add_left hT k) D ∈ 𝒟₃) :
    mlweAdv q n (k + 1) k η 𝒟₂ ≤ mlweAdv q n (k + T) k η 𝒟₃ :=
  mlweAdv_mono_rows q n (Nat.add_le_add_left hT k) hproj

end ModuleLweDef

end Papers.arxiv_2609_38668
