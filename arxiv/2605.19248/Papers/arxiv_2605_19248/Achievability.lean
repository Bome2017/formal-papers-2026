module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Dubey, "Quantum Entanglement Halves
   the Oblivious Update Bandwidth", arXiv:2605.19248, https://arxiv.org/abs/2605.19248. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19248.QuantumProtocol
public import PaperLib.InformationTheory.Coding.ReedSolomon

import all Papers.arxiv_2605_19248.QuantumProtocol
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import TauCeti.LinearAlgebra.Matrix.Rank


/-!
# CSS Achievability Protocols for `α = 2` and General Per-Node Storage `α ≥ 2`

Formalization of Section 5 and the achievability results of Section 7 of Dubey
(`arXiv:2605.19248v2`). Theorems 3 and 6 in `main.tex` omit `2 ≤ k` (required by Lemma 1 and
Step 2); see `README.md#formalization-notes`.
-/

public section
namespace Papers.arxiv_2605_19248
noncomputable section
open Matrix QuantumInformation
open scoped NNRat

/-! ### 1. Section 5: `α = 2` CSS parity existence, achievability, Remark 1, and multi-symbol -/

/-- If stale node `s : Fin n` lies outside `Set.range h` (`h : Fin k ↪ Fin n`), then `k + 1 ≤ n`. -/
theorem card_add_one_le_of_notMem_range {n k : ℕ} {s : Fin n} {h : Fin k ↪ Fin n}
    (hs : s ∉ Set.range h) : k + 1 ≤ n := by
  have hnot : s ∉ Finset.univ.map h := fun hm ↦ let ⟨i, _, hi⟩ := Finset.mem_map.mp hm; hs ⟨i, hi⟩
  simpa [Finset.card_insert_of_notMem hnot] using Finset.card_le_univ (insert s (Finset.univ.map h))

/-- All-ones `X` parity-check vector `(1, …, 1) ∈ 𝔽_q^{1 × k}` (`\label{lem:css_existence}`). -/
def alphaTwoHX (k q : ℕ) : Matrix (Fin 1) (Fin k) (ZMod q) := Matrix.of fun _ _ ↦ 1
/-- `Z` parity-check vector `(1, …, 1, -(k - 1)) ∈ 𝔽_q^{1 × k}` (`\label{lem:css_existence}`). -/
def alphaTwoHZ (k q : ℕ) : Matrix (Fin 1) (Fin k) (ZMod q) :=
  Matrix.of fun _ i ↦ if i.1 + 1 < k then 1 else -(k - 1 : ZMod q)
private lemma rank_fin_one_eq_one {F : Type*} [Field F] {m : ℕ}
    {M : Matrix (Fin 1) (Fin m) F} {i₀ : Fin m} (hi₀ : M 0 i₀ ≠ 0) : M.rank = 1 := by
  refine ((Matrix.rank_eq_card_iff_vecMul_injective M).mpr fun u v huv ↦ ?_).trans (by simp)
  have h0 := congrFun huv i₀; simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_one] at h0
  ext r; fin_cases r; exact mul_right_cancel₀ hi₀ h0

/-- **Lemma `\label{lem:css_existence}`**: for `2 ≤ k` and prime `q ≥ k + 1`, there exist
`H_X, H_Z ∈ 𝔽_q^{1 × k}` with `IsCSSParityPair H_X H_Z`, nonzero entries, and rank `1`. -/
theorem lem_css_existence {q k : ℕ} [Fact (Nat.Prime q)] (hk : 2 ≤ k) (hq : k + 1 ≤ q) :
    ∃ H_X H_Z : Matrix (Fin 1) (Fin k) (ZMod q), IsCSSParityPair H_X H_Z ∧
      (∀ i, H_X 0 i ≠ 0) ∧ (∀ i, H_Z 0 i ≠ 0) ∧ H_X.rank = 1 ∧ H_Z.rank = 1 := by
  let lastIdx : Fin k := ⟨k - 1, by omega⟩
  have hlast_ne : -((k : ZMod q) - 1) ≠ 0 := by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ k), neg_ne_zero, Ne,
      ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hCSS : IsCSSParityPair (alphaTwoHX k q) (alphaTwoHZ k q) := by
    rw [isCSSParityPair_iff]; ext r c; fin_cases r; fin_cases c
    simp only [Matrix.mul_apply, Matrix.transpose_apply, alphaTwoHX, alphaTwoHZ, Matrix.of_apply,
      one_mul, Matrix.zero_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx)]
    have hlast_false : ¬(lastIdx.1 + 1 < k) := by simp [lastIdx]; omega
    have herase : ∀ i ∈ Finset.univ.erase lastIdx,
        (if i.1 + 1 < k then (1 : ZMod q) else -((k : ZMod q) - 1)) = 1 := fun i hi ↦ by
      have : i.1 ≠ k - 1 := fun hv ↦ (Finset.mem_erase.mp hi).1 (Fin.ext hv)
      simp [show i.1 + 1 < k by have := i.2; omega]
    simp only [hlast_false, ↓reduceIte]; rw [Finset.sum_congr rfl herase, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ lastIdx), Finset.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
  have hHX : ∀ i : Fin k, alphaTwoHX k q 0 i ≠ 0 := fun _ ↦ one_ne_zero
  have hHZ : ∀ i : Fin k, alphaTwoHZ k q 0 i ≠ 0 := fun i ↦ by
    simp only [alphaTwoHZ, Matrix.of_apply]; split_ifs <;> [exact one_ne_zero; exact hlast_ne]
  exact ⟨alphaTwoHX k q, alphaTwoHZ k q, hCSS, hHX, hHZ,
    rank_fin_one_eq_one (hHX lastIdx), rank_fin_one_eq_one (hHZ lastIdx)⟩

/-- Section 5 `[[k, k - 2]]_q` CSS oblivious update protocol (`\label{eq:encoding}`), parameterized
by any CSS pair `(H_X, H_Z)` and any codespace density matrix `ρ₀` (`main.tex` line 246). -/
def alphaTwoCSSProtocol {q n k : ℕ} [Fact (Nat.Prime q)]
    {Γ : Fin n → Matrix (Fin 2) (Fin (2 * k)) (ZMod q)} (hMDS : IsMDSGeneratorFamily Γ)
    (s : Fin n) (h : Fin k ↪ Fin n) {H_X H_Z : Matrix (Fin 1) (Fin k) (ZMod q)}
    (hCSS : IsCSSParityPair H_X H_Z) {ρ₀ : CStarMatrix (Fin k → ZMod q) (Fin k → ZMod q) ℂ}
    (hρ₀_dens : CStarMatrix.IsDensityMatrix ρ₀) : QuantumObliviousUpdateProtocol Γ s h where
  H_in _ := ZMod q; H_out _ := ZMod q
  instFintypeIn _ := inferInstance; instDecEqIn _ := inferInstance
  instFintypeOut _ := inferInstance; instDecEqOut _ := inferInstance
  sharedState := ρ₀; isDensity_sharedState := hρ₀_dens
  enc i d := let t := helperReconMatrix hMDS s h i *ᵥ d
    singleQuditPauliChannel (t 0 / H_Z 0 i) (t 1 / H_X 0 i)
  meas _ := pushforwardObservable (fun syn ↦ ![syn.1 0, syn.2 0]) (cssObservable hCSS)

/-- **Corollary `\label{cor:multi}` and logical-state independence**: for any CSS pair `(H_X, H_Z)`
with nonzero entries and any `(0, 0)`-codespace density matrix `ρ₀`, `alphaTwoCSSProtocol` achieves
`CorrectAll`, `CorrectSingleSymbol`, and bandwidth `k * log₂ q`. -/
theorem correctAll_alphaTwoCSSProtocol {q n k : ℕ} [Fact (Nat.Prime q)]
    {Γ : Fin n → Matrix (Fin 2) (Fin (2 * k)) (ZMod q)} (hMDS : IsMDSGeneratorFamily Γ)
    (s : Fin n) (h : Fin k ↪ Fin n) {H_X H_Z : Matrix (Fin 1) (Fin k) (ZMod q)}
    (hCSS : IsCSSParityPair H_X H_Z) (hHX : ∀ i, H_X 0 i ≠ 0) (hHZ : ∀ i, H_Z 0 i ≠ 0)
    {ρ₀ : CStarMatrix (Fin k → ZMod q) (Fin k → ZMod q) ℂ}
    (hρ₀_dens : CStarMatrix.IsDensityMatrix ρ₀)
    (hρ₀_code : (cssObservable hCSS).prob ρ₀ (0, 0) = 1) :
    (alphaTwoCSSProtocol hMDS s h hCSS hρ₀_dens).CorrectAll ∧
      (alphaTwoCSSProtocol hMDS s h hCSS hρ₀_dens).CorrectSingleSymbol ∧
      (alphaTwoCSSProtocol hMDS s h hCSS hρ₀_dens).dimensionBandwidth =
        quantumUpdateBandwidth k 1 q := by
  let P := alphaTwoCSSProtocol hMDS s h hCSS hρ₀_dens
  have hall : P.CorrectAll := fun m m' ↦ by
    let t : Fin k → Fin 2 → ZMod q := fun i ↦ helperReconMatrix hMDS s h i *ᵥ (Γ (h i) *ᵥ m')
    have hrec : P.receivedState m' =
        quditPauliChannel (fun i ↦ t i 0 / H_Z 0 i) (fun i ↦ t i 1 / H_X 0 i) ρ₀ :=
      piChannel_singleQuditPauliChannel _ _ ρ₀
    have hprob :=
      prob_quditPauliChannel_cssEncoding hCSS hHX hHZ (fun i ↦ t i 0) (fun i ↦ t i 1) hρ₀_code
    change (cssObservable hCSS).prob (quditPauliChannel _ _ ρ₀)
      (fun _ ↦ ∑ i, t i 0, fun _ ↦ ∑ i, t i 1) = 1 at hprob; rw [← hrec] at hprob
    have hpush := prob_pushforwardObservable_of_eq_one
      (fun syn : (Fin 1 → ZMod q) × (Fin 1 → ZMod q) ↦ ![syn.1 0, syn.2 0]) (cssObservable hCSS)
      (hrec ▸ (quditPauliChannel _ _).map_isDensityMatrix hρ₀_dens) hprob
    have hout : ![∑ i : Fin k, t i 0, ∑ i : Fin k, t i 1] = Γ s *ᵥ m' := by
      have hsum := sum_helperReconMatrix_mulVec hMDS s h m'
      ext r; fin_cases r <;> simpa [t, Finset.sum_apply] using congrFun hsum _
    change (pushforwardObservable (fun syn ↦ ![syn.1 0, syn.2 0]) (cssObservable hCSS)).prob
      (P.receivedState m') (Γ s *ᵥ m') = 1; rw [← hout]; exact hpush
  exact ⟨hall, hall.correctSingleSymbol, dimensionBandwidth_eq_quantumUpdateBandwidth P
    (fun _ ↦ by simp [P, alphaTwoCSSProtocol, ZMod.card q])⟩

/-- **Theorem `\label{thm:achievability}` (`α = 2` achievability)**: for any `(n, k)` MDS code `Γ`
over `𝔽_q` (`q` prime, `n ≤ q`) with `2 ≤ k` (required by `\label{lem:css_existence}`, omitted in
`main.tex`; see `README.md#formalization-notes`) and `s ∉ Set.range h`, there exists a `1`-qudit per
helper protocol
achieving `CorrectAll`, `CorrectSingleSymbol`, and bandwidth `k * log₂ q`. -/
theorem thm_achievability {q n k : ℕ} [Fact (Nat.Prime q)]
    {Γ : Fin n → Matrix (Fin 2) (Fin (2 * k)) (ZMod q)} (hMDS : IsMDSGeneratorFamily Γ)
    (hk : 2 ≤ k) (hq : n ≤ q) {s : Fin n} {h : Fin k ↪ Fin n} (hs : s ∉ Set.range h) :
    ∃ P : QuantumObliviousUpdateProtocol.{0, 0} Γ s h, P.CorrectAll ∧ P.CorrectSingleSymbol ∧
      (∀ i, Fintype.card (P.H_out i) = q) ∧
      P.dimensionBandwidth = quantumUpdateBandwidth k 1 q := by
  obtain ⟨H_X, H_Z, hCSS, hHX, hHZ, hRankX, hRankZ⟩ :=
    lem_css_existence hk ((card_add_one_le_of_notMem_range hs).trans hq)
  have hdens := isDensityMatrix_cssCodespaceState hCSS hRankX hRankZ
  obtain ⟨hall, hsingle, hbw⟩ := correctAll_alphaTwoCSSProtocol hMDS s h hCSS hHX hHZ hdens
    (prob_cssCodespaceState_zero hCSS hRankX hRankZ)
  exact ⟨alphaTwoCSSProtocol hMDS s h hCSS hdens, hall, hsingle, fun _ ↦ ZMod.card q, hbw⟩

/-- **Remark 1 (`main.tex` lines 272–274)**: for `2 < α`, any `α × 2` transfer matrix `M` has
`M.rank ≤ 2` and non-surjective `mulVecLin`. -/
theorem single_qudit_transfer_not_surjective_of_two_lt {q α : ℕ} [Fact (Nat.Prime q)]
    (hα : 2 < α) (M : Matrix (Fin α) (Fin 2) (ZMod q)) :
    M.rank ≤ 2 ∧ ¬ Function.Surjective M.mulVecLin := by
  have hrk : M.rank ≤ 2 := by simpa using M.rank_le_card_width
  refine ⟨hrk, fun hsurj ↦ ?_⟩
  have hfull : M.rank = α := by
    rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  omega

/-- **Remark 1 (`main.tex` lines 272–274)**: at `α = 2`, `Matrix.diagonal ![a, b]` (`a, b ≠ 0`) has
rank `2` and bijective `mulVecLin`. -/
theorem single_qudit_transfer_bijective_alpha_two {q : ℕ} [Fact (Nat.Prime q)]
    {a b : ZMod q} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.diagonal ![a, b]).rank = 2 ∧
      Function.Bijective (Matrix.diagonal ![a, b]).mulVecLin := by
  have hdet : (Matrix.diagonal ![a, b]).det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; exact mul_ne_zero ha hb
  have hrk : (Matrix.diagonal ![a, b]).rank = 2 := by simpa using Matrix.rank_of_det_ne_zero hdet
  have hinj : Function.Injective (Matrix.diagonal ![a, b]).mulVecLin :=
    (Matrix.rank_eq_card_iff_mulVec_injective _).mp (by simpa using hrk)
  exact ⟨hrk, hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-! ### 2. Section 7 Step 1 (`generalHZ`) and Remark `\label{rem:explicit_hx}` (`explicitHX`) -/

/-- Per-helper qudit allocation `⌈α / 2⌉ = (α + 1) / 2` (`main.tex` line 360). -/
def ceilHalf (α : ℕ) : ℕ := (α + 1) / 2
/-- Definitional unfolding of `ceilHalf`. -/
theorem ceilHalf_def (α : ℕ) : ceilHalf α = (α + 1) / 2 := by rfl
/-- Number of `X`-stabilizer rows `⌊α / 2⌋ = α - ⌈α / 2⌉` (`main.tex` line 360). -/
def floorHalf (α : ℕ) : ℕ := α - ceilHalf α
/-- Definitional unfolding of `floorHalf`. -/
theorem floorHalf_def (α : ℕ) : floorHalf α = α - ceilHalf α := by rfl
/-- `ceilHalf α + floorHalf α = α` for every `α : ℕ`. -/
@[simp] theorem ceilHalf_add_floorHalf (α : ℕ) : ceilHalf α + floorHalf α = α := by
  simp only [ceilHalf, floorHalf]; omega
/-- `floorHalf α ≤ ceilHalf α` for every `α : ℕ`. -/
theorem floorHalf_le_ceilHalf (α : ℕ) : floorHalf α ≤ ceilHalf α := by
  simp only [ceilHalf, floorHalf]; omega

/-- Evaluation points `1, 2, …, n_q` in `ZMod q` (`main.tex` line 363). -/
def cssEvalPt {q n_q : ℕ} (j : Fin n_q) : ZMod q := (j.1 + 1 : ZMod q)
/-- Definitional unfolding of `cssEvalPt`. -/
@[simp] theorem cssEvalPt_apply {q n_q : ℕ} (j : Fin n_q) :
    cssEvalPt (q := q) j = (j.1 + 1 : ZMod q) := by rfl
/-- When `n_q < q`, the evaluation points `cssEvalPt : Fin n_q → ZMod q` are distinct. -/
theorem injective_cssEvalPt {q n_q : ℕ} (hq : n_q < q) :
    Function.Injective (cssEvalPt (q := q) (n_q := n_q)) := fun i j hij ↦ by
  have : NeZero q := ⟨by omega⟩
  have hval := congrArg ZMod.val (show ((i.1 + 1 : ℕ) : ZMod q) = (j.1 + 1 : ℕ) by
    simpa [cssEvalPt] using hij)
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  exact Fin.ext (by omega)

/-- Step 1 Vandermonde `Z`-check matrix `H_Z ∈ 𝔽_q^{⌈α/2⌉ × (⌈α/2⌉ k)}` (`main.tex` line 363). -/
def generalHZ (α k q : ℕ) : Matrix (Fin (ceilHalf α)) (Fin (ceilHalf α * k)) (ZMod q) :=
  Matrix.of fun r j ↦ (cssEvalPt j) ^ (r : ℕ)
/-- Entry formula `(j + 1) ^ r` for `generalHZ`. -/
@[simp] theorem generalHZ_apply (α k q : ℕ) (r : Fin (ceilHalf α)) (j : Fin (ceilHalf α * k)) :
    generalHZ α k q r j = (cssEvalPt j) ^ (r : ℕ) := by rfl
private lemma generalHZ_eq_grs {α k q : ℕ} [Fact (Nat.Prime q)] :
    generalHZ α k q = TauCeti.grsVandermonde cssEvalPt 1 (ceilHalf α) := by ext; simp
/-- **Step 1 of `\label{thm:general_achievability}`**: for `1 ≤ k` and `ceilHalf α * k < q`,
`generalHZ α k q` has rank `ceilHalf α` and kernel dimension `ceilHalf α * (k - 1)`. -/
theorem rank_generalHZ {α k q : ℕ} [Fact (Nat.Prime q)] (hk : 1 ≤ k) (hq : ceilHalf α * k < q) :
    (generalHZ α k q).rank = ceilHalf α ∧
      Module.finrank (ZMod q) (LinearMap.ker (generalHZ α k q).mulVecLin) =
        ceilHalf α * (k - 1) := by
  have hli : LinearIndependent (ZMod q) (generalHZ α k q).row := by
    rw [generalHZ_eq_grs]; exact TauCeti.linearIndependent_row_grsVandermonde
      (injective_cssEvalPt hq) 1 (by rw [Fintype.card_fin]; exact Nat.le_mul_of_pos_right _ hk)
  refine ⟨by simpa using hli.rank_matrix, ?_⟩
  rw [Matrix.finrank_ker_mulVecLin_of_linearIndependent_rows hli, Fintype.card_fin,
    Fintype.card_fin, Nat.mul_sub_one]

/-- Column subblock `M|_{I_h}` on helper `h`'s qudit block `I_h` (`main.tex` line 368). -/
def helperSubblock {R : Type*} {r β k : ℕ} (M : Matrix (Fin r) (Fin (β * k)) R) (h : Fin k) :
    Matrix (Fin r) (Fin β) R := M.submatrix id fun m ↦ quditBlockIdxEquiv β k (h, m)
/-- Entry formula for `helperSubblock`. -/
@[simp] theorem helperSubblock_apply {R : Type*} {r β k : ℕ}
    (M : Matrix (Fin r) (Fin (β * k)) R) (h : Fin k) (i : Fin r) (m : Fin β) :
    helperSubblock M h i m = M i (quditBlockIdxEquiv β k (h, m)) := by rfl
/-- Decomposing `M *ᵥ quditBlockEquiv β k R u` as `∑ h, helperSubblock M h *ᵥ u h`. -/
theorem mulVec_quditBlockEquiv_eq_sum_helperSubblock {R : Type*} [CommSemiring R] {r β k : ℕ}
    (M : Matrix (Fin r) (Fin (β * k)) R) (u : Fin k → Fin β → R) :
    M *ᵥ quditBlockEquiv β k R u = ∑ h : Fin k, helperSubblock M h *ᵥ u h := by
  ext i; rw [Finset.sum_apply, Matrix.mulVec, dotProduct, ← (quditBlockIdxEquiv β k).sum_comp,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp [Matrix.mulVec, dotProduct, helperSubblock, quditBlockEquiv_apply_idx]
private lemma rank_helperSubblock_grsVandermonde {α k q r : ℕ} [Fact (Nat.Prime q)]
    (hq : ceilHalf α * k < q) (v : Fin (ceilHalf α * k) → (ZMod q)ˣ) (hr : r ≤ ceilHalf α)
    (h : Fin k) : (helperSubblock (TauCeti.grsVandermonde cssEvalPt v r) h).rank = r := by
  have heq : helperSubblock (TauCeti.grsVandermonde cssEvalPt v r) h =
      TauCeti.grsVandermonde (fun m ↦ cssEvalPt (quditBlockIdxEquiv (ceilHalf α) k (h, m)))
        (fun m ↦ v (quditBlockIdxEquiv (ceilHalf α) k (h, m))) r := by ext; simp [helperSubblock]
  have hinj : Function.Injective (fun m : Fin (ceilHalf α) ↦
      cssEvalPt (q := q) (quditBlockIdxEquiv (ceilHalf α) k (h, m))) :=
    (injective_cssEvalPt hq).comp fun _ _ hm ↦
      (Prod.ext_iff.mp ((quditBlockIdxEquiv (ceilHalf α) k).injective hm)).2
  rw [heq]
  simpa using (TauCeti.linearIndependent_row_grsVandermonde hinj _ (by simpa using hr)).rank_matrix
/-- Every helper subblock `helperSubblock (generalHZ α k q) h` has full rank `ceilHalf α`. -/
theorem rank_helperSubblock_generalHZ {α k q : ℕ} [Fact (Nat.Prime q)] (hq : ceilHalf α * k < q)
    (h : Fin k) : (helperSubblock (generalHZ α k q) h).rank = ceilHalf α := by
  rw [generalHZ_eq_grs]; exact rank_helperSubblock_grsVandermonde hq 1 le_rfl h

/-- Deterministic GRS/Lagrange `X`-check matrix `explicitHX` (`\label{rem:explicit_hx}`). -/
def explicitHX {α k q : ℕ} [Fact (Nat.Prime q)] (hq : ceilHalf α * k < q) :
    Matrix (Fin (floorHalf α)) (Fin (ceilHalf α * k)) (ZMod q) :=
  Matrix.of fun i j ↦ (TauCeti.grsNodalUnit (injective_cssEvalPt hq) j : ZMod q) * cssEvalPt j ^ i.1
/-- **Remark `\label{rem:explicit_hx}` (Explicit deterministic `H_X`)**: for `2 ≤ k` and
`ceilHalf α * k < q`, `explicitHX hq` forms a CSS pair with `generalHZ α k q` with full subblock
and global rank `floorHalf α`. -/
theorem rem_explicit_hx {α k q : ℕ} [Fact (Nat.Prime q)] (hk : 2 ≤ k) (hq : ceilHalf α * k < q) :
    IsCSSParityPair (explicitHX hq) (generalHZ α k q) ∧
      (∀ h : Fin k, (helperSubblock (explicitHX hq) h).rank = floorHalf α) ∧
      (explicitHX hq).rank = floorHalf α := by
  have hinj := injective_cssEvalPt hq
  have hCSS : IsCSSParityPair (explicitHX hq) (generalHZ α k q) := by
    rw [isCSSParityPair_iff]; ext i r
    simp only [Matrix.mul_apply, Matrix.transpose_apply, explicitHX, generalHZ, Matrix.of_apply,
      Matrix.zero_apply, mul_assoc, ← pow_add]
    have heval (j : Fin (ceilHalf α * k)) : (cssEvalPt j : ZMod q) ^ ((i : ℕ) + (r : ℕ)) =
        (Polynomial.X ^ ((i : ℕ) + (r : ℕ)) : Polynomial (ZMod q)).eval (cssEvalPt j) := by simp
    simp_rw [heval]; apply TauCeti.sum_grsNodalUnit_mul_eval_eq_zero hinj
    rw [Fintype.card_fin, Polynomial.degree_X_pow]; exact Nat.cast_lt.mpr (by
      have := i.2; have := r.2; have := ceilHalf_add_floorHalf α
      have : α ≤ ceilHalf α * 2 := by simp only [ceilHalf]; omega
      have := Nat.mul_le_mul_left (ceilHalf α) hk; omega)
  have hsub : ∀ h : Fin k, (helperSubblock (explicitHX hq) h).rank = floorHalf α := fun h ↦ by
    have heq : explicitHX hq =
        TauCeti.grsVandermonde cssEvalPt (TauCeti.grsNodalUnit hinj) (floorHalf α) := by
      ext; simp [explicitHX]
    rw [heq]; exact rank_helperSubblock_grsVandermonde hq _ (floorHalf_le_ceilHalf α) h
  exact ⟨hCSS, hsub, le_antisymm (by simpa using (explicitHX hq).rank_le_card_height)
    ((hsub ⟨0, by omega⟩).symm.trans_le (Matrix.rank_submatrix_le _ _ _))⟩

/-! ### 3. Section 7 Step 2: Schwartz--Zippel existence proof (`step2_schwartz_zippel_hx`) -/

private lemma surjective_mulVecLin_of_rank_eq {F : Type*} [Field F] {r β : ℕ}
    {A : Matrix (Fin r) (Fin β) F} (hrk : A.rank = r) : Function.Surjective A.mulVecLin := by
  rw [← LinearMap.range_eq_top]; apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank, hrk, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
/-- Restriction map `π_h : ker (generalHZ α k q) →ₗ (Fin ⌈α/2⌉ → 𝔽_q)` (`main.tex` line 372). -/
def kerBlockRestrict (α k q : ℕ) [Fact (Nat.Prime q)] (h : Fin k) :
    LinearMap.ker (generalHZ α k q).mulVecLin →ₗ[ZMod q] (Fin (ceilHalf α) → ZMod q) where
  toFun v m := v.1 (quditBlockIdxEquiv (ceilHalf α) k (h, m))
  map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- **Step 2 restriction surjectivity (`main.tex` line 372)**: for `2 ≤ k` and `ceilHalf α * k < q`,
`ker (kerBlockRestrict α k q h)` has dimension `ceilHalf α * (k - 2)` and `kerBlockRestrict` is
surjective. -/
theorem finrank_ker_and_surjective_kerBlockRestrict {α k q : ℕ} [Fact (Nat.Prime q)]
    (hk : 2 ≤ k) (hq : ceilHalf α * k < q) (h : Fin k) :
    Module.finrank (ZMod q) (LinearMap.ker (kerBlockRestrict α k q h)) =
        ceilHalf α * (k - 2) ∧ Function.Surjective (kerBlockRestrict α k q h) := by
  let h' : Fin k := if h.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hh' : h' ≠ h := by
    dsimp only [h']; split_ifs with hh0 <;> intro heq <;>
      have hv := congrArg Fin.val heq <;> simp at hv <;> omega
  have hsum_single (j₀ : Fin k) (x₀ : Fin (ceilHalf α) → ZMod q) :
      ∑ j : Fin k, helperSubblock (generalHZ α k q) j *ᵥ
        (Pi.single j₀ x₀ : Fin k → Fin (ceilHalf α) → ZMod q) j =
        helperSubblock (generalHZ α k q) j₀ *ᵥ x₀ := by
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, Matrix.mulVec_zero])
      (by simp), Pi.single_eq_same]
  have hsurj : Function.Surjective (kerBlockRestrict α k q h) := fun w ↦ by
    obtain ⟨u', hu'⟩ := surjective_mulVecLin_of_rank_eq (rank_helperSubblock_generalHZ hq h')
      (-(helperSubblock (generalHZ α k q) h *ᵥ w))
    refine ⟨⟨quditBlockEquiv (ceilHalf α) k (ZMod q) (Pi.single h w + Pi.single h' u'), ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_quditBlockEquiv_eq_sum_helperSubblock]
      simp only [Pi.add_apply, Matrix.mulVec_add, Finset.sum_add_distrib, hsum_single]
      change _ + (helperSubblock (generalHZ α k q) h').mulVecLin u' = 0; rw [hu', add_neg_cancel]
    · ext m; simp [kerBlockRestrict, quditBlockEquiv_apply_idx, Pi.single_eq_of_ne hh'.symm]
  have hrng : Module.finrank (ZMod q) (LinearMap.range (kerBlockRestrict α k q h)) = ceilHalf α :=
    by rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  have hrn := LinearMap.finrank_range_add_finrank_ker (kerBlockRestrict α k q h)
  rw [hrng, (rank_generalHZ (by omega : 1 ≤ k) hq).2, show k - 1 = (k - 2) + 1 by omega, mul_add,
    mul_one] at hrn
  exact ⟨by omega, hsurj⟩

/-- Candidate `H_X` parameterized by a basis `b` of `ker (generalHZ α k q)` and coefficients `c`. -/
def paramHX {α k q N : ℕ} [Fact (Nat.Prime q)]
    (b : Module.Basis (Fin N) (ZMod q) (LinearMap.ker (generalHZ α k q).mulVecLin))
    (c : Fin (floorHalf α * N) → ZMod q) :
    Matrix (Fin (floorHalf α)) (Fin (ceilHalf α * k)) (ZMod q) :=
  Matrix.of fun i j ↦ ∑ l : Fin N, c (finProdFinEquiv (i, l)) * (b l).1 j
/-- Every `paramHX b c` satisfies `IsCSSParityPair (paramHX b c) (generalHZ α k q)`. -/
theorem isCSSParityPair_paramHX {α k q N : ℕ} [Fact (Nat.Prime q)]
    (b : Module.Basis (Fin N) (ZMod q) (LinearMap.ker (generalHZ α k q).mulVecLin))
    (c : Fin (floorHalf α * N) → ZMod q) : IsCSSParityPair (paramHX b c) (generalHZ α k q) := by
  rw [isCSSParityPair_iff]; ext i r
  simp only [Matrix.mul_apply, Matrix.transpose_apply, paramHX, Matrix.of_apply, Matrix.zero_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun l _ ↦ ?_
  have hbl : (generalHZ α k q *ᵥ (b l).1) r = 0 := congrFun (b l).2 r
  have hrew : (∑ j : Fin (ceilHalf α * k), c (finProdFinEquiv (i, l)) * (b l).1 j *
      generalHZ α k q r j) = c (finProdFinEquiv (i, l)) * (generalHZ α k q *ᵥ (b l).1) r := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, hbl, mul_zero]
private def minorBlockPoly {α k q N : ℕ} [Fact (Nat.Prime q)]
    (b : Module.Basis (Fin N) (ZMod q) (LinearMap.ker (generalHZ α k q).mulVecLin)) (h : Fin k) :
    MvPolynomial (Fin (floorHalf α * N)) (ZMod q) :=
  (Matrix.of fun (i m : Fin (floorHalf α)) ↦ ∑ l : Fin N,
    MvPolynomial.C ((b l).1 (quditBlockIdxEquiv (ceilHalf α) k
      (h, Fin.castLE (floorHalf_le_ceilHalf α) m))) * MvPolynomial.X (finProdFinEquiv (i, l))).det
/-- Product polynomial `F = ∏ h : Fin k, g_h` (`main.tex` line 376). -/
def minorProductPoly {α k q N : ℕ} [Fact (Nat.Prime q)]
    (b : Module.Basis (Fin N) (ZMod q) (LinearMap.ker (generalHZ α k q).mulVecLin)) :
    MvPolynomial (Fin (floorHalf α * N)) (ZMod q) := ∏ h : Fin k, minorBlockPoly b h
/-- Bad parameter tuples `c` where some helper subblock of `paramHX b c` drops rank. -/
def badParamSet {α k q N : ℕ} [Fact (Nat.Prime q)]
    (b : Module.Basis (Fin N) (ZMod q) (LinearMap.ker (generalHZ α k q).mulVecLin)) :
    Finset (Fin (floorHalf α * N) → ZMod q) :=
  Finset.univ.filter fun c ↦ ∃ h : Fin k, (helperSubblock (paramHX b c) h).rank < floorHalf α
private lemma totalDegree_det_le_of_entry_le_one {σ R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (MvPolynomial σ R)) (hM : ∀ i j, (M i j).totalDegree ≤ 1) :
    M.det.totalDegree ≤ m := by
  rw [Matrix.det_apply]; refine MvPolynomial.totalDegree_finsetSum_le fun π _ ↦ ?_
  have hprod : (∏ i : Fin m, M (π i) i).totalDegree ≤ m :=
    (MvPolynomial.totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hM (π i) i).trans (by simp))
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simpa [hs] using hprod
private lemma eval_minorBlockPoly {α k q N : ℕ} [Fact (Nat.Prime q)]
    (b : Module.Basis (Fin N) (ZMod q) (LinearMap.ker (generalHZ α k q).mulVecLin)) (h : Fin k)
    (c : Fin (floorHalf α * N) → ZMod q) : MvPolynomial.eval c (minorBlockPoly b h) =
      ((helperSubblock (paramHX b c) h).submatrix id
        (Fin.castLEEmb (floorHalf_le_ceilHalf α))).det := by
  rw [minorBlockPoly, RingHom.map_det (MvPolynomial.eval c)]; congr 1; ext i m
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, helperSubblock, paramHX, mul_comm]

/-- **Schwartz--Zippel union bound (`main.tex` lines 374–377)**: `minorProductPoly b ≠ 0`,
`totalDegree ≤ k * floorHalf α`, and bad fraction `≤ (k * floorHalf α) / q < 1`. -/
theorem schwartz_zippel_minorProductPoly {α k q N : ℕ} [Fact (Nat.Prime q)]
    (hk : 2 ≤ k) (hq : ceilHalf α * k < q)
    (b : Module.Basis (Fin N) (ZMod q) (LinearMap.ker (generalHZ α k q).mulVecLin)) :
    minorProductPoly b ≠ 0 ∧ (minorProductPoly b).totalDegree ≤ k * floorHalf α ∧
      ((badParamSet b).card : ℚ≥0) / ((q : ℚ≥0) ^ (floorHalf α * N)) ≤
        (k * floorHalf α : ℚ≥0) / (q : ℚ≥0) ∧ (k * floorHalf α : ℚ≥0) / (q : ℚ≥0) < 1 := by
  have hg_ne (h : Fin k) : minorBlockPoly b h ≠ 0 := by
    let stdVec (i : Fin (floorHalf α)) : Fin (ceilHalf α) → ZMod q :=
      Pi.single (Fin.castLE (floorHalf_le_ceilHalf α) i) 1
    choose v hv using fun i ↦ (finrank_ker_and_surjective_kerBlockRestrict hk hq h).2 (stdVec i)
    let c₀ : Fin (floorHalf α * N) → ZMod q := fun idx ↦
      b.repr (v (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2
    have hsub_one : (helperSubblock (paramHX b c₀) h).submatrix id
        (Fin.castLEEmb (floorHalf_le_ceilHalf α)) = 1 := by
      ext i m; rw [Matrix.submatrix_apply, id_eq, Fin.castLEEmb_apply, helperSubblock,
        Matrix.submatrix_apply, id_eq, paramHX, Matrix.of_apply, Matrix.one_apply]
      simp only [c₀, Equiv.symm_apply_apply]
      have hv_sum := congrFun (congrArg (kerBlockRestrict α k q h) (b.sum_repr (v i)))
        (Fin.castLE (floorHalf_le_ceilHalf α) m)
      rw [map_sum, hv i] at hv_sum
      simp only [LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        kerBlockRestrict, LinearMap.coe_mk, AddHom.coe_mk] at hv_sum
      rw [hv_sum]; simp [stdVec, Pi.single_apply, (Fin.castLE_injective _).eq_iff, eq_comm]
    intro hg0; have hev := eval_minorBlockPoly b h c₀
    rw [hg0, map_zero, hsub_one, Matrix.det_one] at hev; exact one_ne_zero hev.symm
  have hF_ne : minorProductPoly b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun h _ ↦ hg_ne h
  have hg_deg (h : Fin k) : (minorBlockPoly b h).totalDegree ≤ floorHalf α :=
    totalDegree_det_le_of_entry_le_one _ fun _ _ ↦ by
      rw [Matrix.of_apply]
      exact MvPolynomial.totalDegree_finsetSum_le fun _ _ ↦ (MvPolynomial.totalDegree_mul _ _).trans
        (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
  have hF_deg : (minorProductPoly b).totalDegree ≤ k * floorHalf α :=
    (MvPolynomial.totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_sum fun h _ ↦ hg_deg h).trans (by simp))
  have hbad_sub : badParamSet b ⊆
      (Fintype.piFinset fun _ : Fin (floorHalf α * N) ↦ (Finset.univ : Finset (ZMod q))).filter
        (fun c ↦ MvPolynomial.eval c (minorProductPoly b) = 0) := fun c hc ↦ by
    rw [Fintype.piFinset_univ]
    simp only [badParamSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    obtain ⟨h, hlt⟩ := hc; rw [minorProductPoly, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ h) ?_; rw [eval_minorBlockPoly]; by_contra hdet
    have := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
      ⟨(Equiv.refl _).toEmbedding, Fin.castLEEmb (floorHalf_le_ceilHalf α), hdet⟩; omega
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hF_ne (Finset.univ : Finset (ZMod q))
  simp only [Finset.card_univ, ZMod.card q] at hsz
  have hdegQ : ((minorProductPoly b).totalDegree : ℚ≥0) ≤ k * floorHalf α := by
    exact_mod_cast hF_deg
  have hfrac : ((badParamSet b).card : ℚ≥0) / ((q : ℚ≥0) ^ (floorHalf α * N)) ≤
      (k * floorHalf α : ℚ≥0) / (q : ℚ≥0) :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hbad_sub))
      (by positivity)).trans (hsz.trans (by gcongr))
  have hlt1 : (k * floorHalf α : ℚ≥0) / (q : ℚ≥0) < 1 := by
    rw [div_lt_one (Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos)]
    exact_mod_cast
      (Nat.mul_le_mul_left k (floorHalf_le_ceilHalf α)).trans_lt (mul_comm k (ceilHalf α) ▸ hq)
  exact ⟨hF_ne, hF_deg, hfrac, hlt1⟩

/-- **Step 2 of `\label{thm:general_achievability}` (`main.tex` lines 367–377)**: for `2 ≤ k` and
`ceilHalf α * k < q`, Schwartz--Zippel yields `H_X` with `IsCSSParityPair H_X (generalHZ α k q)` and
full subblock and global rank `floorHalf α`. -/
theorem step2_schwartz_zippel_hx {α k q : ℕ} [Fact (Nat.Prime q)]
    (hk : 2 ≤ k) (hq : ceilHalf α * k < q) :
    ∃ H_X : Matrix (Fin (floorHalf α)) (Fin (ceilHalf α * k)) (ZMod q),
      IsCSSParityPair H_X (generalHZ α k q) ∧
        (∀ h : Fin k, (helperSubblock H_X h).rank = floorHalf α) ∧ H_X.rank = floorHalf α := by
  let b := (Module.finBasis (ZMod q) (LinearMap.ker (generalHZ α k q).mulVecLin)).reindex
    (finCongr (rank_generalHZ (by omega : 1 ≤ k) hq).2)
  obtain ⟨_, _, hfrac, hlt1⟩ := schwartz_zippel_minorProductPoly hk hq b
  have hcard_lt : (badParamSet b).card <
      (Finset.univ : Finset (Fin (floorHalf α * (ceilHalf α * (k - 1))) → ZMod q)).card := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card q, Fintype.card_fin]
    exact_mod_cast (div_lt_one (pow_pos (Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos) _)).mp
      (hfrac.trans_lt hlt1)
  have hex : ∃ c, ∀ h : Fin k, floorHalf α ≤ (helperSubblock (paramHX b c) h).rank := by
    by_contra hall; push Not at hall
    have heq : badParamSet b = Finset.univ := Finset.filter_eq_self.mpr fun c _ ↦ hall c
    rw [heq] at hcard_lt; exact lt_irrefl _ hcard_lt
  obtain ⟨c, hc⟩ := hex
  have hsub : ∀ h : Fin k, (helperSubblock (paramHX b c) h).rank = floorHalf α := fun h ↦
    le_antisymm (by simpa using (helperSubblock (paramHX b c) h).rank_le_card_height) (hc h)
  exact ⟨paramHX b c, isCSSParityPair_paramHX b c, hsub,
    le_antisymm (by simpa using (paramHX b c).rank_le_card_height)
      ((hsub ⟨0, by omega⟩).symm.trans_le (Matrix.rank_submatrix_le _ _ _))⟩

/-! ### 4. Section 7 Steps 3–6: Block transfer matrix, `generalCSSProtocol`, and achievability -/

/-- **Step 3 of `\label{thm:general_achievability}` (`main.tex` lines 378–380)**: full subblock
ranks `r_z` and `r_x` yield block-diagonal transfer rank `r_x + r_z` and solvability. -/
theorem exists_block_transfer_solution {q r_x r_z β k : ℕ} [Fact (Nat.Prime q)]
    {H_X : Matrix (Fin r_z) (Fin (β * k)) (ZMod q)}
    {H_Z : Matrix (Fin r_x) (Fin (β * k)) (ZMod q)} {j : Fin k}
    (hSubX : (helperSubblock H_X j).rank = r_z) (hSubZ : (helperSubblock H_Z j).rank = r_x) :
    (Matrix.fromBlocks (helperSubblock H_Z j) 0 0 (helperSubblock H_X j)).rank = r_x + r_z ∧
      ∀ (t_X : Fin r_x → ZMod q) (t_Z : Fin r_z → ZMod q), ∃ x_j z_j : Fin β → ZMod q,
        helperSubblock H_Z j *ᵥ x_j = t_X ∧ helperSubblock H_X j *ᵥ z_j = t_Z := by
  have hsurjZ := surjective_mulVecLin_of_rank_eq hSubZ
  have hsurjX := surjective_mulVecLin_of_rank_eq hSubX
  have hsurj_blk : Function.Surjective
      (Matrix.fromBlocks (helperSubblock H_Z j) 0 0 (helperSubblock H_X j)).mulVecLin := fun y ↦ by
    obtain ⟨x_j, hx⟩ := hsurjZ (y ∘ Sum.inl); obtain ⟨z_j, hz⟩ := hsurjX (y ∘ Sum.inr)
    refine ⟨Sum.elim x_j z_j, ?_⟩; rw [Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add]
    ext (u | u) <;> [exact congrFun hx u; exact congrFun hz u]
  have hrk :
      (Matrix.fromBlocks (helperSubblock H_Z j) 0 0 (helperSubblock H_X j)).rank = r_x + r_z := by
    rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj_blk, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  exact ⟨hrk, fun t_X t_Z ↦
    let ⟨x_j, hx⟩ := hsurjZ t_X; let ⟨z_j, hz⟩ := hsurjX t_Z; ⟨x_j, z_j, hx, hz⟩⟩

private def splitAlpha (α : ℕ) : Fin (ceilHalf α) ⊕ Fin (floorHalf α) ≃ Fin α :=
  finSumFinEquiv.trans (finCongr (ceilHalf_add_floorHalf α))
private def combineSyndrome (α : ℕ) {R : Type*}
    (syn : (Fin (ceilHalf α) → R) × (Fin (floorHalf α) → R)) : Fin α → R :=
  fun u ↦ Sum.elim syn.1 syn.2 ((splitAlpha α).symm u)
private lemma reindexChannel_symm_reindexChannel {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (e : A ≃ B) (X : CStarMatrix B B ℂ) :
    reindexChannel e (reindexChannel e.symm X) = X := by
  ext b₁ b₂; rw [reindexChannel_apply, reindexChannel_apply]; simp
private def blockSol {q r β k : ℕ} [Fact (Nat.Prime q)]
    {M : Matrix (Fin r) (Fin (β * k)) (ZMod q)} {j : Fin k}
    (hSub : (helperSubblock M j).rank = r) (y : Fin r → ZMod q) : Fin β → ZMod q :=
  (surjective_mulVecLin_of_rank_eq hSub y).choose
private lemma blockSol_spec {q r β k : ℕ} [Fact (Nat.Prime q)]
    {M : Matrix (Fin r) (Fin (β * k)) (ZMod q)} {j : Fin k}
    (hSub : (helperSubblock M j).rank = r) (y : Fin r → ZMod q) :
    helperSubblock M j *ᵥ blockSol hSub y = y :=
  (surjective_mulVecLin_of_rank_eq hSub y).choose_spec

/-- General `⌈α / 2⌉`-qudit CSS oblivious update protocol (`main.tex` lines 381–390). -/
def generalCSSProtocol {q n α k : ℕ} [Fact (Nat.Prime q)]
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) (ZMod q)} (hMDS : IsMDSGeneratorFamily Γ)
    (s : Fin n) (h : Fin k ↪ Fin n)
    {H_X : Matrix (Fin (floorHalf α)) (Fin (ceilHalf α * k)) (ZMod q)}
    {H_Z : Matrix (Fin (ceilHalf α)) (Fin (ceilHalf α * k)) (ZMod q)}
    (hCSS : IsCSSParityPair H_X H_Z)
    (hSubX : ∀ j : Fin k, (helperSubblock H_X j).rank = floorHalf α)
    (hSubZ : ∀ j : Fin k, (helperSubblock H_Z j).rank = ceilHalf α)
    (hRankX : H_X.rank = floorHalf α) (hRankZ : H_Z.rank = ceilHalf α) :
    QuantumObliviousUpdateProtocol Γ s h where
  H_in _ := Fin (ceilHalf α) → ZMod q; H_out _ := Fin (ceilHalf α) → ZMod q
  instFintypeIn _ := inferInstance; instDecEqIn _ := inferInstance
  instFintypeOut _ := inferInstance; instDecEqOut _ := inferInstance
  sharedState :=
    reindexChannel (quditBlockEquiv (ceilHalf α) k (ZMod q)).symm (cssCodespaceState H_X H_Z)
  isDensity_sharedState :=
    (reindexChannel _).map_isDensityMatrix (isDensityMatrix_cssCodespaceState hCSS hRankX hRankZ)
  enc j d := let t := helperReconMatrix hMDS s h j *ᵥ d
    quditPauliChannel (blockSol (hSubZ j) (fun r ↦ t (splitAlpha α (Sum.inl r))))
      (blockSol (hSubX j) (fun r ↦ t (splitAlpha α (Sum.inr r))))
  meas _ := pushforwardObservable (combineSyndrome α)
    (reindexObservable (quditBlockEquiv (ceilHalf α) k (ZMod q)).symm (cssObservable hCSS))
/-- **Steps 4–6 correctness and bandwidth for `generalCSSProtocol`**. -/
theorem correctAll_generalCSSProtocol {q n α k : ℕ} [Fact (Nat.Prime q)]
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) (ZMod q)} (hMDS : IsMDSGeneratorFamily Γ)
    (s : Fin n) (h : Fin k ↪ Fin n)
    {H_X : Matrix (Fin (floorHalf α)) (Fin (ceilHalf α * k)) (ZMod q)}
    {H_Z : Matrix (Fin (ceilHalf α)) (Fin (ceilHalf α * k)) (ZMod q)}
    (hCSS : IsCSSParityPair H_X H_Z)
    (hSubX : ∀ j : Fin k, (helperSubblock H_X j).rank = floorHalf α)
    (hSubZ : ∀ j : Fin k, (helperSubblock H_Z j).rank = ceilHalf α)
    (hRankX : H_X.rank = floorHalf α) (hRankZ : H_Z.rank = ceilHalf α) :
    let P := generalCSSProtocol hMDS s h hCSS hSubX hSubZ hRankX hRankZ
    P.CorrectAll ∧ P.CorrectSingleSymbol ∧ (∀ i, Fintype.card (P.H_out i) = q ^ ceilHalf α) ∧
      P.dimensionBandwidth = quantumUpdateBandwidth k (ceilHalf α) q := by
  let P := generalCSSProtocol hMDS s h hCSS hSubX hSubZ hRankX hRankZ
  let e := quditBlockEquiv (ceilHalf α) k (ZMod q)
  have hall : P.CorrectAll := fun m m' ↦ by
    let t : Fin k → Fin α → ZMod q := fun j ↦ helperReconMatrix hMDS s h j *ᵥ (Γ (h j) *ᵥ m')
    let x := fun j ↦ blockSol (hSubZ j) (fun r ↦ t j (splitAlpha α (Sum.inl r)))
    let z := fun j ↦ blockSol (hSubX j) (fun r ↦ t j (splitAlpha α (Sum.inr r)))
    let ρ_rec : CStarMatrix (Fin k → Fin (ceilHalf α) → ZMod q)
        (Fin k → Fin (ceilHalf α) → ZMod q) ℂ := P.receivedState m'
    have hrec : ρ_rec =
        reindexChannel e.symm (quditPauliChannel (e x) (e z) (cssCodespaceState H_X H_Z)) := by
      rw [← reindexChannel_symm_reindexChannel e.symm ρ_rec]; congr 1
      exact (reindexChannel_piChannel_quditPauliChannel x z _).trans
        (congrArg _ (reindexChannel_symm_reindexChannel e _))
    have hprob_reidx : (reindexObservable e.symm (cssObservable hCSS)).prob ρ_rec
        (H_Z *ᵥ e x, H_X *ᵥ e z) = 1 := by
      rw [hrec, prob_reindexObservable_reindexChannel]
      exact prob_quditPauliChannel_cssObservable_of_codespace hCSS (e x) (e z)
        (prob_cssCodespaceState_zero hCSS hRankX hRankZ)
    have hpush := prob_pushforwardObservable_of_eq_one (combineSyndrome α)
      (reindexObservable e.symm (cssObservable hCSS))
      (hrec ▸ (reindexChannel _).map_isDensityMatrix ((quditPauliChannel _ _).map_isDensityMatrix
        (isDensityMatrix_cssCodespaceState hCSS hRankX hRankZ))) hprob_reidx
    have hcomb : combineSyndrome α (H_Z *ᵥ e x, H_X *ᵥ e z) = Γ s *ᵥ m' := by
      rw [mulVec_quditBlockEquiv_eq_sum_helperSubblock H_Z x,
        mulVec_quditBlockEquiv_eq_sum_helperSubblock H_X z]
      simp_rw [x, z, blockSol_spec]; have hsum := sum_helperReconMatrix_mulVec hMDS s h m'
      ext u; rw [combineSyndrome]
      rcases hsplit : (splitAlpha α).symm u with r | r
      · have hu : splitAlpha α (Sum.inl r) = u := by rw [← hsplit, Equiv.apply_symm_apply]
        simpa [Finset.sum_apply, hu, t] using congrFun hsum u
      · have hu : splitAlpha α (Sum.inr r) = u := by rw [← hsplit, Equiv.apply_symm_apply]
        simpa [Finset.sum_apply, hu, t] using congrFun hsum u
    change (pushforwardObservable (combineSyndrome α)
      (reindexObservable e.symm (cssObservable hCSS))).prob ρ_rec (Γ s *ᵥ m') = 1
    rw [← hcomb]; exact hpush
  have hcard : ∀ i : Fin k, Fintype.card (P.H_out i) = q ^ ceilHalf α :=
    fun _ ↦ by simp [P, generalCSSProtocol, ZMod.card q]
  exact ⟨hall, hall.correctSingleSymbol, hcard,
    dimensionBandwidth_eq_quantumUpdateBandwidth P hcard⟩

/-- **Theorem `\label{thm:general_achievability}` (General achievability for `α ≥ 2`)**: for any
`(n, k)` MDS code `Γ` over `𝔽_q` with `2 ≤ α`, `2 ≤ k` (required by Step 2, omitted in `main.tex`;
see `README.md#formalization-notes`), prime `q > ceilHalf α * k`, and `s ∉ Set.range h`, there
exists a `ceilHalf α`
qudit per helper protocol achieving bandwidth `⌈α / 2⌉ * k * log₂ q`, strictly beating every
classical `α`-bounded protocol. -/
theorem thm_general_achievability {q n α k : ℕ} [Fact (Nat.Prime q)]
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) (ZMod q)} (hMDS : IsMDSGeneratorFamily Γ)
    (hα : 2 ≤ α) (hk : 2 ≤ k) (hq : ceilHalf α * k < q)
    {s : Fin n} {h : Fin k ↪ Fin n} (hs : s ∉ Set.range h) :
    ∃ P : QuantumObliviousUpdateProtocol.{0, 0} Γ s h, P.CorrectAll ∧ P.CorrectSingleSymbol ∧
      (∀ i, Fintype.card (P.H_out i) = q ^ ceilHalf α) ∧
      P.dimensionBandwidth = quantumUpdateBandwidth k (ceilHalf α) q ∧
      ∀ P_cl : ClassicalObliviousUpdateProtocol.{0} Γ s h,
        P_cl.CorrectBounded α → P.dimensionBandwidth < P_cl.bandwidth := by
  obtain ⟨hRankZ, _⟩ := rank_generalHZ (by omega : 1 ≤ k) hq
  obtain ⟨H_X, hCSS, hSubX, hRankX⟩ := step2_schwartz_zippel_hx hk hq
  have hSubZ := rank_helperSubblock_generalHZ hq
  obtain ⟨hall, hsingle, hcard, hbw⟩ :=
    correctAll_generalCSSProtocol hMDS s h hCSS hSubX hSubZ hRankX hRankZ
  refine ⟨generalCSSProtocol hMDS s h hCSS hSubX hSubZ hRankX hRankZ, hall, hsingle, hcard, hbw,
    fun P_cl hcl ↦ ?_⟩
  have hcl_lb := (classical_lower_bound_of_le_two_mul hMDS (by omega : 1 ≤ k)
    (by omega : α ≤ 2 * α) hs P_cl hcl).2; rw [ZMod.card q] at hcl_lb
  have hlt_ceil : (ceilHalf α : ℝ) < α := by
    exact_mod_cast (show ceilHalf α < α by simp only [ceilHalf]; omega)
  have hlog_pos : 0 < Real.logb 2 (q : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (Fact.out : Nat.Prime q).one_lt)
  have hmul_lt : (k : ℝ) * (ceilHalf α : ℝ) < (α : ℝ) * (k : ℝ) := by
    rw [mul_comm (α : ℝ) (k : ℝ)]; exact mul_lt_mul_of_pos_left hlt_ceil (by positivity)
  exact (hbw.trans (quantumUpdateBandwidth_def k (ceilHalf α) q)).trans_lt
    ((mul_lt_mul_of_pos_right hmul_lt hlog_pos).trans_le hcl_lb)

/-! ### 5. Worked example `\label{rem:worked_example}` (`α = 3, k = 3, q = 7`) -/

section WorkedExample
local instance instFactPrimeSevenAchievability : Fact (Nat.Prime 7) := ⟨by decide⟩
/-- Worked-example `2 × 6` Vandermonde `Z`-check matrix over `𝔽_7` (`main.tex` line 395). -/
def workedExampleHZ : Matrix (Fin 2) (Fin 6) (ZMod 7) := generalHZ 3 3 7
/-- Explicit matrix entries `!![1, 1, 1, 1, 1, 1; 1, 2, 3, 4, 5, 6]` of `workedExampleHZ`. -/
theorem workedExampleHZ_eq : workedExampleHZ = !![1, 1, 1, 1, 1, 1; 1, 2, 3, 4, 5, 6] := by decide
/-- Worked-example `1 × 6` `X`-check matrix `(6, 6, 1, 6, 1, 1)` (`main.tex` line 396). -/
def workedExampleHX : Matrix (Fin 1) (Fin 6) (ZMod 7) := !![6, 6, 1, 6, 1, 1]
/-- `3`-interleaved `(n, k) = (4, 3)` Reed--Solomon MDS storage generators over `𝔽_7`. -/
def workedExampleGenerators : Fin 4 → Matrix (Fin 3) (Fin (3 * 3)) (ZMod 7) :=
  interleavedRSGenerators ⟨cssEvalPt, injective_cssEvalPt (by decide)⟩ 3 3
/-- Helper node embedding `(0, 1, 2) : Fin 3 ↪ Fin 4` for stale node `3`. -/
def workedExampleHelpers : Fin 3 ↪ Fin 4 := Fin.castLEEmb (by decide)
/-- Explicit value `(i.1 : Fin 4)` of `workedExampleHelpers`. -/
@[simp] theorem workedExampleHelpers_apply (i : Fin 3) :
    workedExampleHelpers i = Fin.castLE (by decide) i := by rfl
/-- Stale node `3` is outside `Set.range workedExampleHelpers`. -/
theorem notMem_range_workedExampleHelpers : (3 : Fin 4) ∉ Set.range workedExampleHelpers := by
  rintro ⟨i, hi⟩; fin_cases i <;> exact absurd hi (by decide)
/-- **Remark `\label{rem:worked_example}` (`α = 3, k = 3, q = 7`, `main.tex` lines 393–397)**:
verifies `IsCSSParityPair workedExampleHX workedExampleHZ`, full rank `1` of all helper subblocks,
`dim ker H_Z = 4`, `(3 * 1 : ℚ≥0) / 7 = 3 / 7`, and an end-to-end `(4, 3)` MDS protocol. -/
theorem rem_worked_example :
    IsCSSParityPair workedExampleHX workedExampleHZ ∧
      (∀ h : Fin 3, (helperSubblock (β := 2) workedExampleHX h).rank = 1) ∧
      Module.finrank (ZMod 7) (LinearMap.ker workedExampleHZ.mulVecLin) = 4 ∧
      ((3 * 1 : ℚ≥0) / 7 = 3 / 7) ∧ IsMDSGeneratorFamily workedExampleGenerators ∧
      ∃ P : QuantumObliviousUpdateProtocol.{0, 0} workedExampleGenerators 3 workedExampleHelpers,
        P.CorrectAll ∧ P.CorrectSingleSymbol ∧ (∀ i, Fintype.card (P.H_out i) = 49) ∧
          P.dimensionBandwidth = quantumUpdateBandwidth 3 2 7 := by
  have hCSS : IsCSSParityPair workedExampleHX workedExampleHZ := by rw [isCSSParityPair_iff]; decide
  have hSubX : ∀ h : Fin 3, (helperSubblock (β := 2) workedExampleHX h).rank = 1 := fun h ↦ by
    fin_cases h <;> exact rank_fin_one_eq_one (i₀ := (0 : Fin 2)) (by decide)
  have hRankX : workedExampleHX.rank = 1 := rank_fin_one_eq_one (i₀ := (0 : Fin 6)) (by decide)
  obtain ⟨hRankZ, hKerZ⟩ := rank_generalHZ (α := 3) (k := 3) (q := 7) (by decide) (by decide)
  have hSubZ := rank_helperSubblock_generalHZ (α := 3) (k := 3) (q := 7) (by decide)
  have hMDS : IsMDSGeneratorFamily workedExampleGenerators :=
    isMDSGeneratorFamily_interleavedRS _ 3 (by decide)
  let P := generalCSSProtocol (α := 3) hMDS 3 workedExampleHelpers hCSS hSubX hSubZ hRankX hRankZ
  obtain ⟨hall, hsingle, hcard, hbw⟩ := correctAll_generalCSSProtocol (α := 3) hMDS 3
    workedExampleHelpers hCSS hSubX hSubZ hRankX hRankZ
  exact ⟨hCSS, hSubX, hKerZ, by norm_num, hMDS, P, hall, hsingle,
    fun i ↦ (hcard i).trans (by decide), hbw⟩
end WorkedExample
end
end Papers.arxiv_2605_19248
