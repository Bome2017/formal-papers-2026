module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Dektor, Eugene Dumitrescu, Chao Yang,
   "Sampling two-dimensional isometric tensor network states", arXiv:2602.02245,
   https://arxiv.org/abs/2602.02245, DOI: https://doi.org/10.1016/j.jocs.2026.102939. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02245.BenchmarksGHZ
public import CslibFrontier.Foundations.Quantum.Measurement

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Finset.Card

/-!
# Section 4 W-State Benchmark, Exact Bond-Dimension-2 2D isoTNS, and Preparation Circuit

This module formalizes the W-state benchmark and its hyperspherical amplitude-shifting quantum
circuit from Section 4 of `arXiv:2602.02245` (`main.tex`,
lines 666–777):

1. **W-state (`eq:W`, lines 666–674, 721, 744)**:
   - `bitWeight`, `gridWeight`, `wAmplitude`, `wState`, `wState_norm`, and `w_support_card`
     (`= (M + 1) * (N + 1)`).
   - Explicit bond-dimension-2 2D isoTNS `wIsoTNS M N` for every `(M + 1) × (N + 1)` lattice,
     proved isometric (`wIsoTNS_isIsoTNS`), bond-bounded (`wIsoTNS_maxBond_le_two`), exact
     (`wIsoTNS_eval`), and having zero KL divergence under both Algorithm 4
     (`wIsoTNS_sample_klDiv_eq_zero`) and Algorithm 6 with `K ≥ (M + 1) * (N + 1)`
     (`wIsoTNS_topK_klDiv_eq_zero`).
2. **Hyperspherical amplitude-shifting quantum circuit (`main.tex`, line 673)**:
   - `ctrlRY`, `revCNOT`, `ampShiftGate = revCNOT * ctrlRY` (proved unitary with exact action
     `|1,0⟩ ↦ cos(θ/2)|1,0⟩ + sin(θ/2)|0,1⟩`), and the serial `n`-qubit circuit `wCircuitState`
     with angles `θ_i = 2 arccos(√(1 / (n - i)))` (`0 ≤ i ≤ n - 2`), proved to prepare the exact
     uniform `n`-qubit W-state (`wCircuitState_eq_wState1D`).
3. **Unconditional non-degenerate `3 × 3` W-state joint non-vacuity witness**
   (`nondegenerate_3x3_w_witness`).
-/

open scoped BigOperators Matrix ComplexConjugate

public section

namespace Papers.arxiv_2602_02245

open DimVec

private theorem fin2_eq_zero_or_one' (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem one_ne_zero_fin2 : (1 : Fin 2) ≠ 0 := by decide

/-! ### Part 1: W-State (`eq:W`) and Exact Bond-Dimension-2 2D isoTNS -/

/-- Hamming weight (number of `1`s) of a 1D bitstring `r : Fin N → Fin 2`. -/
def bitWeight {N : ℕ} (r : Fin N → Fin 2) : ℕ :=
  ∑ j : Fin N, (r j).val

/-- Total Hamming weight (number of excitations) of an `M × N` bitstring grid. -/
def gridWeight {M N : ℕ} (σ : Fin M → Fin N → Fin 2) : ℕ :=
  ∑ i : Fin M, bitWeight (σ i)

/-- Exact W-state amplitude on an `(M + 1) × (N + 1)` qubit lattice (`eq:W`, line 669). -/
noncomputable def wAmplitude (M N : ℕ) (σ : Fin (M + 1) → Fin (N + 1) → Fin 2) : ℂ :=
  if gridWeight σ = 1 then ((1 / Real.sqrt ((M + 1) * (N + 1)) : ℝ) : ℂ) else 0

/-- Exact W quantum state `|W⟩ = (1 / √((M+1)(N+1))) ∑_{i,j} |e_{ij}⟩`. -/
noncomputable def wState (M N : ℕ) :
    EuclideanSpace ℂ (Fin (M + 1) → Fin (N + 1) → Fin 2) :=
  WithLp.toLp 2 (wAmplitude M N)

/-- Basis configuration with a single excitation `1` at site `(i₀, j₀)` and `0` elsewhere. -/
def singleExcitationGrid {M N : ℕ} (p : Fin M × Fin N) : Fin M → Fin N → Fin 2 :=
  fun i j ↦ if (i, j) = p then 1 else 0

private theorem gridWeight_eq_sum_prod {M N : ℕ} (σ : Fin M → Fin N → Fin 2) :
    gridWeight σ = ∑ p : Fin M × Fin N, (σ p.1 p.2).val := by
  rw [Fintype.sum_prod_type]
  rfl

private theorem gridWeight_eq_one_iff_exists_singleExcitation {M N : ℕ}
    (σ : Fin M → Fin N → Fin 2) :
    gridWeight σ = 1 ↔ ∃ p : Fin M × Fin N, σ = singleExcitationGrid p := by
  rw [gridWeight_eq_sum_prod]
  constructor
  · intro h1
    have hex : ∃ p : Fin M × Fin N, (σ p.1 p.2).val ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ p : Fin M × Fin N, (σ p.1 p.2).val = 0 :=
        Finset.sum_eq_zero fun p _ ↦ hnone p
      omega
    obtain ⟨p₀, hp₀⟩ := hex
    have hval1 : (σ p₀.1 p₀.2).val = 1 := by
      rcases fin2_eq_zero_or_one' (σ p₀.1 p₀.2) with h | h
      · exact absurd (by simp [h]) hp₀
      · simp [h]
    have hrest : ∀ p : Fin M × Fin N, p ≠ p₀ → (σ p.1 p.2).val = 0 := by
      intro p hne
      have hsplit := Finset.add_sum_erase Finset.univ (fun q : Fin M × Fin N ↦ (σ q.1 q.2).val)
        (Finset.mem_univ p₀)
      rw [h1, hval1] at hsplit
      have hsum0 : ∑ q ∈ Finset.univ.erase p₀, (σ q.1 q.2).val = 0 := by omega
      exact (Finset.sum_eq_zero_iff.mp hsum0) p (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ p⟩)
    refine ⟨p₀, funext fun i ↦ funext fun j ↦ ?_⟩
    unfold singleExcitationGrid
    by_cases hp : (i, j) = p₀
    · subst hp
      rw [ite_eq_left rfl]
      exact Fin.ext hval1
    · rw [ite_eq_right hp]
      exact Fin.ext (hrest (i, j) hp)
  · rintro ⟨p₀, rfl⟩
    rw [Finset.sum_eq_single p₀]
    · simp [singleExcitationGrid]
    · intro p _ hne; simp [singleExcitationGrid, hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- The W-state distribution has exact support size `(M + 1) * (N + 1)`. -/
theorem w_support_card (M N : ℕ) :
    (Finset.univ.filter fun σ : Fin (M + 1) → Fin (N + 1) → Fin 2 ↦
      0 < ‖wAmplitude M N σ‖ ^ 2).card = (M + 1) * (N + 1) := by
  have hsq : ‖((1 / Real.sqrt ((M + 1) * (N + 1)) : ℝ) : ℂ)‖ ^ 2 =
      1 / (((M + 1) * (N + 1) : ℕ) : ℝ) := by
    have h := inv_sqrt_norm_sq ((M + 1) * (N + 1))
    simpa [Nat.cast_mul] using h
  have hpos : (0 : ℝ) < 1 / (((M + 1) * (N + 1) : ℕ) : ℝ) := by positivity
  have hbij :
      (Finset.univ : Finset (Fin (M + 1) × Fin (N + 1))).card =
        (Finset.univ.filter fun σ : Fin (M + 1) → Fin (N + 1) → Fin 2 ↦
          0 < ‖wAmplitude M N σ‖ ^ 2).card := by
    refine Finset.card_bij (fun p _ ↦ singleExcitationGrid p) ?_ ?_ ?_
    · intro p _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold wAmplitude
      have hw : gridWeight (singleExcitationGrid p) = 1 :=
        (gridWeight_eq_one_iff_exists_singleExcitation _).mpr ⟨p, rfl⟩
      rw [ite_eq_left hw, hsq]
      exact hpos
    · intro p₁ _ p₂ _ heq
      have h1 := congrFun (congrFun heq p₁.1) p₁.2
      simp only [singleExcitationGrid, ↓reduceIte] at h1
      by_contra hne
      rw [ite_eq_right hne] at h1
      exact Fin.zero_ne_one h1.symm
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      have hpos' := hσ.2
      unfold wAmplitude at hpos'
      by_cases hw : gridWeight σ = 1
      · obtain ⟨p, hp⟩ := (gridWeight_eq_one_iff_exists_singleExcitation σ).mp hw
        exact ⟨p, Finset.mem_univ p, hp.symm⟩
      · rw [ite_eq_right hw] at hpos'
        simp at hpos'
  rw [← hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- The W-state has unit Euclidean norm (`‖wState M N‖ = 1`). -/
theorem wState_norm (M N : ℕ) : ‖wState M N‖ = 1 := by
  have hsq : ‖((1 / Real.sqrt ((M + 1) * (N + 1)) : ℝ) : ℂ)‖ ^ 2 =
      1 / (((M + 1) * (N + 1) : ℕ) : ℝ) := by
    have h := inv_sqrt_norm_sq ((M + 1) * (N + 1))
    simpa [Nat.cast_mul] using h
  have hnorm_sq : ‖wState M N‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum :
        ∑ σ : Fin (M + 1) → Fin (N + 1) → Fin 2, ‖(wState M N).ofLp σ‖ ^ 2 =
          ∑ σ ∈ Finset.univ.filter (fun σ ↦ 0 < ‖wAmplitude M N σ‖ ^ 2),
            (1 / (((M + 1) * (N + 1) : ℕ) : ℝ)) := by
      rw [← Finset.sum_subset
        (Finset.filter_subset (fun σ ↦ 0 < ‖wAmplitude M N σ‖ ^ 2) Finset.univ)]
      · refine Finset.sum_congr rfl fun σ hσ ↦ ?_
        have hpos := (Finset.mem_filter.mp hσ).2
        by_cases hw : gridWeight σ = 1
        · rw [wState, WithLp.ofLp_toLp, wAmplitude, ite_eq_left hw, hsq]
        · simp [wAmplitude, hw] at hpos
      · intro σ _ hnot
        rw [Finset.mem_filter] at hnot
        have hle : ¬0 < ‖wAmplitude M N σ‖ ^ 2 := fun h ↦ hnot ⟨Finset.mem_univ σ, h⟩
        exact le_antisymm (not_lt.mp hle) (sq_nonneg _)
    rw [hsum, Finset.sum_const, w_support_card M N, nsmul_eq_mul]
    have hne : (((M + 1) * (N + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  nlinarith [norm_nonneg (wState M N)]

private noncomputable def wMidSite (h : ℕ) : Fin 2 → Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 1) ℂ :=
  fun σ u b ↦ Matrix.of fun _ _ ↦
    if u = 0 then (if σ = 0 ∧ b = 0 then 1 else 0)
    else if σ = 1 ∧ b = 0 then ((Real.sqrt (1 / (h : ℝ)) : ℝ) : ℂ)
    else if σ = 0 ∧ b = 1 then ((Real.sqrt (((h - 1 : ℕ) : ℝ) / (h : ℝ)) : ℝ) : ℂ)
    else 0

private theorem wMidSite_iso {h : ℕ} (hh : 2 ≤ h) : IsUpLeftIsometry (wMidSite h) :=
  (isUpLeftIsometry_iff _).mpr fun u u' l l' ↦ by
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have h1_nonneg : (0 : ℝ) ≤ 1 / (h : ℝ) := by positivity
    have h2_nonneg : (0 : ℝ) ≤ ((h - 1 : ℕ) : ℝ) / (h : ℝ) := by positivity
    have hsum_eq : (1 / (h : ℝ)) + ((h - 1 : ℕ) : ℝ) / (h : ℝ) = 1 := by
      have hcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
      rw [hcast]
      field_simp [hh_pos.ne']
      ring
    fin_cases l; fin_cases l'
    rcases fin2_eq_zero_or_one' u with rfl | rfl <;>
      rcases fin2_eq_zero_or_one' u' with rfl | rfl
    · simp [wMidSite, Fin.sum_univ_two]
    · simp [wMidSite, Fin.sum_univ_two]
    · simp [wMidSite, Fin.sum_univ_two]
    · simp only [wMidSite, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, one_ne_zero_fin2,
        ↓reduceIte, Fin.zero_ne_one, and_false, and_self, and_true,
        star_zero, mul_zero, add_zero, zero_add]
      rw [Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_add, Real.mul_self_sqrt h1_nonneg,
        Real.mul_self_sqrt h2_nonneg, add_comm, hsum_eq, Complex.ofReal_one]

/-- Single-column W-state contraction amplitude (`u = 0` demands weight `0`; `u = 1` demands weight
`1` with amplitude `1 / √h`). -/
private noncomputable def wColAmp (h : ℕ) (c : Fin h → Fin 2) (u : Fin 2) : ℂ :=
  if u = 0 then (if bitWeight c = 0 then 1 else 0)
  else if bitWeight c = 1 then ((1 / Real.sqrt (h : ℝ) : ℝ) : ℂ) else 0

/-- Lower `m + 1` vertical-tree rows of the bond-dimension-2 W-state 2D isoTNS. -/
noncomputable def wLowerGrid : (m N : ℕ) → PEPSGrid 2 N (m + 1) (dimConst 2 N)
  | 0, N => .cons (uniformVertBottomRow vertCopyBotSite N) .nil
  | m + 1, N => .cons (uniformVertRow (wMidSite (m + 2)) N) (wLowerGrid m N)

private theorem wLowerGrid_iso : ∀ (m N : ℕ), (wLowerGrid m N).IsAllUpLeftIsometric
  | 0, N => (PEPSGrid.isAllUpLeftIsometric_cons _ _).mpr
      ⟨uniformVertBottomRow_isAllUpLeftIsometric vertCopyBotSite vertCopyBotSite_iso N,
        PEPSGrid.isAllUpLeftIsometric_nil⟩
  | m + 1, N => (PEPSGrid.isAllUpLeftIsometric_cons _ _).mpr
      ⟨uniformVertRow_isAllUpLeftIsometric (wMidSite (m + 2)) (wMidSite_iso (by omega)) N,
        wLowerGrid_iso m N⟩

private theorem wLowerGrid_maxBond : ∀ (m N : ℕ), (wLowerGrid m N).maxBond ≤ 2
  | 0, N => by
    rw [wLowerGrid, PEPSGrid.maxBond_cons, PEPSGrid.maxBond_nil]
    have h := uniformVertBottomRow_maxBond_le vertCopyBotSite (le_refl 2) N
    omega
  | m + 1, N => by
    rw [wLowerGrid, PEPSGrid.maxBond_cons]
    have h1 := uniformVertRow_maxBond_le (wMidSite (m + 2)) (le_refl 2) (le_refl 2) N
    have h2 := wLowerGrid_maxBond m N
    omega

private theorem wLowerGrid_evalVec :
    ∀ (m N : ℕ) (σ : Fin (m + 1) → Fin N → Fin 2) (u : BondIdx (dimConst 2 N)),
      (wLowerGrid m N).evalVec σ u =
        bondProd (fun j u_j ↦ wColAmp (m + 1) (fun i ↦ σ i j) u_j) u
  | 0, N, σ, u => by
    rw [wLowerGrid, PEPSGrid.evalVec_cons]
    have hsum :
        ∑ b : BondIdx (DimVec.ones N),
            (uniformVertBottomRow vertCopyBotSite N).eval (σ 0) u b *
              (PEPSGrid.nil : PEPSGrid 2 N 0 (DimVec.ones N)).evalVec (σ ∘ Fin.succ) b =
          (uniformVertBottomRow vertCopyBotSite N).eval (σ 0) u (DimVec.onesIdx N) := by
      rw [Finset.sum_eq_single (DimVec.onesIdx N)]
      · rw [PEPSGrid.evalVec_nil, mul_one]
      · intro b _ hne; exact absurd (DimVec.eq_onesIdx b) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, uniformVertBottomRow_eval]
    congr 1
    funext j u_j
    fin_cases u_j <;> rcases fin2_eq_zero_or_one' (σ 0 j) with h | h <;>
      simp [vertCopyBotSite_apply, wColAmp, bitWeight, h]
  | m + 1, N, σ, u => by
    rw [wLowerGrid, PEPSGrid.evalVec_cons]
    simp_rw [wLowerGrid_evalVec m N (σ ∘ Fin.succ), sum_uniformVertRow_mul_bondProd]
    congr 1
    funext j u_j
    have hbw : bitWeight (fun i : Fin (m + 2) ↦ σ i j) =
        (σ 0 j).val + bitWeight (fun i : Fin (m + 1) ↦ σ i.succ j) := by
      simp [bitWeight, Fin.sum_univ_succ]
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hsqrt1 : Real.sqrt (1 / ((m + 2 : ℕ) : ℝ)) = 1 / Real.sqrt ((m + 2 : ℕ) : ℝ) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hsqrt2 :
        Real.sqrt (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) * (1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) =
          1 / Real.sqrt ((m + 2 : ℕ) : ℝ) := by
      rw [Real.sqrt_div hm1_pos.le]
      have hne : Real.sqrt ((m + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm1_pos).ne'
      field_simp [hne]
    rw [Fin.sum_univ_two]
    rcases fin2_eq_zero_or_one' u_j with rfl | rfl
    · rcases fin2_eq_zero_or_one' (σ 0 j) with h0 | h0
      · by_cases ht : bitWeight (fun i : Fin (m + 1) ↦ σ i.succ j) = 0
        · simp [wMidSite, wColAmp, hbw, h0, ht]
        · have hne : bitWeight (fun i : Fin (m + 2) ↦ σ i j) ≠ 0 := by omega
          simp [wMidSite, wColAmp, h0, ht, hne]
      · have hne : bitWeight (fun i : Fin (m + 2) ↦ σ i j) ≠ 0 := by
          rw [hbw, h0]; simp
        simp [wMidSite, wColAmp, h0, hne]
    · rcases fin2_eq_zero_or_one' (σ 0 j) with h0 | h0
      · by_cases ht : bitWeight (fun i : Fin (m + 1) ↦ σ i.succ j) = 1
        · have hw1 : bitWeight (fun i : Fin (m + 2) ↦ σ i j) = 1 := by
            rw [hbw, h0, ht]; simp
          simp only [wMidSite, wColAmp, Matrix.of_apply, Function.comp_apply, h0, ht, hw1,
            one_ne_zero_fin2, ↓reduceIte, Fin.zero_ne_one, and_false, false_and, and_self,
            Nat.one_ne_zero, zero_mul, zero_add]
          rw [← Complex.ofReal_mul]
          exact congrArg Complex.ofReal hsqrt2
        · have hne : bitWeight (fun i : Fin (m + 2) ↦ σ i j) ≠ 1 := by
            rw [hbw, h0]; simpa using ht
          simp [wMidSite, wColAmp, h0, ht, hne]
      · by_cases ht : bitWeight (fun i : Fin (m + 1) ↦ σ i.succ j) = 0
        · have hw1 : bitWeight (fun i : Fin (m + 2) ↦ σ i j) = 1 := by
            rw [hbw, h0, ht]; simp
          simp only [wMidSite, wColAmp, Matrix.of_apply, Function.comp_apply, h0, ht, hw1,
            one_ne_zero_fin2, ↓reduceIte, and_self, and_false, false_and, Nat.zero_ne_one,
            mul_one, zero_mul, add_zero]
          exact congrArg Complex.ofReal hsqrt1
        · have hne : bitWeight (fun i : Fin (m + 2) ↦ σ i j) ≠ 1 := by
            rw [hbw, h0]; simp; omega
          simp [wMidSite, wColAmp, h0, ht, hne]

private noncomputable def wTopTail1Site (w : ℕ) :
    Fin 2 → Fin 1 → Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun σ _ _ ↦ Matrix.of fun l r ↦
    if l = 0 then (if σ = 0 ∧ r = 0 then 1 else 0)
    else if σ = 1 ∧ r = 0 then ((Real.sqrt (1 / (w : ℝ)) : ℝ) : ℂ)
    else if σ = 0 ∧ r = 1 then ((Real.sqrt (((w - 1 : ℕ) : ℝ) / (w : ℝ)) : ℝ) : ℂ)
    else 0

private noncomputable def wTopLast1Site : Fin 2 → Fin 1 → Fin 1 → Matrix (Fin 2) (Fin 1) ℂ :=
  fun σ _ _ ↦ Matrix.of fun l _ ↦ if σ = l then 1 else 0

/-- Top-row tail for `M = 0` (`1 × (k + 1)` W-state, down-bonds all `1`). -/
noncomputable def wTopTail1 : (k : ℕ) → RowMPO 2 (DimVec.ones (k + 1)) (DimVec.ones (k + 1)) 2
  | 0 => .cons wTopLast1Site .nil
  | k + 1 => .cons (wTopTail1Site (k + 2)) (wTopTail1 k)

private noncomputable def wTopTail2Site (m w : ℕ) :
    Fin 2 → Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  let S : ℝ := (((m + 2) * w : ℕ) : ℝ)
  fun σ _ b ↦ Matrix.of fun l r ↦
    if l = 0 then (if σ = 0 ∧ b = 0 ∧ r = 0 then 1 else 0)
    else if σ = 1 ∧ b = 0 ∧ r = 0 then ((Real.sqrt (1 / S) : ℝ) : ℂ)
    else if σ = 0 ∧ b = 1 ∧ r = 0 then ((Real.sqrt (((m + 1 : ℕ) : ℝ) / S) : ℝ) : ℂ)
    else if σ = 0 ∧ b = 0 ∧ r = 1 then
      ((Real.sqrt ((((m + 2) * (w - 1) : ℕ) : ℝ) / S) : ℝ) : ℂ)
    else 0

private noncomputable def wTopLast2Site (m : ℕ) :
    Fin 2 → Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 1) ℂ :=
  let S : ℝ := ((m + 2 : ℕ) : ℝ)
  fun σ _ b ↦ Matrix.of fun l _ ↦
    if l = 0 then (if σ = 0 ∧ b = 0 then 1 else 0)
    else if σ = 1 ∧ b = 0 then ((Real.sqrt (1 / S) : ℝ) : ℂ)
    else if σ = 0 ∧ b = 1 then ((Real.sqrt (((m + 1 : ℕ) : ℝ) / S) : ℝ) : ℂ)
    else 0

/-- Top-row tail for `M = m + 1` (`(m + 2) × (k + 1)` W-state, down-bonds all `2`). -/
noncomputable def wTopTail2 (m : ℕ) :
    (k : ℕ) → RowMPO 2 (DimVec.ones (k + 1)) (dimConst 2 (k + 1)) 2
  | 0 => .cons (wTopLast2Site m) .nil
  | k + 1 => .cons (wTopTail2Site m (k + 2)) (wTopTail2 m k)

private theorem wTopTail1_iso : ∀ k : ℕ, (wTopTail1 k).IsAllUpLeftIsometric
  | 0 => (RowMPO.isAllUpLeftIsometric_cons _ _).mpr
      ⟨(isUpLeftIsometry_iff _).mpr fun u u' l l' ↦ by
        fin_cases u; fin_cases u'; fin_cases l <;> fin_cases l' <;>
          simp [wTopLast1Site],
        RowMPO.isAllUpLeftIsometric_nil⟩
  | k + 1 => (RowMPO.isAllUpLeftIsometric_cons _ _).mpr
      ⟨(isUpLeftIsometry_iff _).mpr fun u u' l l' ↦ by
        have hw : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have h1 : (0 : ℝ) ≤ 1 / ((k + 2 : ℕ) : ℝ) := by positivity
        have h2 : (0 : ℝ) ≤ (((k + 2 - 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) := by positivity
        have hsum : (1 / ((k + 2 : ℕ) : ℝ)) + (((k + 2 - 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) = 1 := by
          have hc : ((k + 2 - 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k + 2), Nat.cast_one]
          rw [hc]; field_simp [hw.ne']; ring
        fin_cases u; fin_cases u'
        rcases fin2_eq_zero_or_one' l with rfl | rfl <;>
          rcases fin2_eq_zero_or_one' l' with rfl | rfl
        · simp [wTopTail1Site, Fin.sum_univ_two]
        · simp [wTopTail1Site, Fin.sum_univ_two]
        · simp [wTopTail1Site, Fin.sum_univ_two]
        · simp only [wTopTail1Site, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply,
            one_ne_zero_fin2, ↓reduceIte, Fin.zero_ne_one, and_false, and_self, and_true,
            star_zero, mul_zero, add_zero, zero_add]
          rw [Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.ofReal_mul,
            ← Complex.ofReal_mul, ← Complex.ofReal_add, Real.mul_self_sqrt h1,
            Real.mul_self_sqrt h2, add_comm, hsum, Complex.ofReal_one],
        wTopTail1_iso k⟩

private theorem wTopTail2_iso (m : ℕ) : ∀ k : ℕ, (wTopTail2 m k).IsAllUpLeftIsometric
  | 0 => (RowMPO.isAllUpLeftIsometric_cons _ _).mpr
      ⟨(isUpLeftIsometry_iff _).mpr fun u u' l l' ↦ by
        have hS : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        have h1 : (0 : ℝ) ≤ 1 / ((m + 2 : ℕ) : ℝ) := by positivity
        have h2 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by positivity
        have hsum : 1 / ((m + 2 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) = 1 := by
          have hc : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          field_simp [hS.ne']; linarith
        fin_cases u; fin_cases u'
        rcases fin2_eq_zero_or_one' l with rfl | rfl <;>
          rcases fin2_eq_zero_or_one' l' with rfl | rfl
        · simp [wTopLast2Site, Fin.sum_univ_two]
        · simp [wTopLast2Site, Fin.sum_univ_two]
        · simp [wTopLast2Site, Fin.sum_univ_two]
        · simp only [wTopLast2Site, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply,
            one_ne_zero_fin2, ↓reduceIte, Fin.zero_ne_one, and_false, and_self, and_true,
            star_zero, mul_zero, add_zero, zero_add]
          rw [Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.ofReal_mul,
            ← Complex.ofReal_mul, ← Complex.ofReal_add, Real.mul_self_sqrt h1,
            Real.mul_self_sqrt h2, add_comm, hsum, Complex.ofReal_one],
        RowMPO.isAllUpLeftIsometric_nil⟩
  | k + 1 => (RowMPO.isAllUpLeftIsometric_cons _ _).mpr
      ⟨(isUpLeftIsometry_iff _).mpr fun u u' l l' ↦ by
        let S : ℝ := (((m + 2) * (k + 2) : ℕ) : ℝ)
        have hS : (0 : ℝ) < S := by positivity
        have h1 : (0 : ℝ) ≤ 1 / S := by positivity
        have h2 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / S := by positivity
        have h3 : (0 : ℝ) ≤ (((m + 2) * (k + 2 - 1) : ℕ) : ℝ) / S := by positivity
        have hsum : 1 / S + ((m + 1 : ℕ) : ℝ) / S +
            (((m + 2) * (k + 2 - 1) : ℕ) : ℝ) / S = 1 := by
          have hc : (1 : ℝ) + ((m + 1 : ℕ) : ℝ) + (((m + 2) * (k + 2 - 1) : ℕ) : ℝ) = S := by
            dsimp only [S]
            have hsub : k + 2 - 1 = k + 1 := by omega
            rw [hsub]; push_cast; ring
          field_simp [hS.ne']; linarith
        fin_cases u; fin_cases u'
        rcases fin2_eq_zero_or_one' l with rfl | rfl <;>
          rcases fin2_eq_zero_or_one' l' with rfl | rfl
        · simp [wTopTail2Site, Fin.sum_univ_two]
        · simp [wTopTail2Site, Fin.sum_univ_two]
        · simp [wTopTail2Site, Fin.sum_univ_two]
        · simp only [wTopTail2Site, Fin.sum_univ_two, Matrix.of_apply,
            one_ne_zero_fin2, ↓reduceIte, Fin.zero_ne_one, and_false, and_self, and_true,
            star_zero, mul_zero, add_zero, zero_add]
          rw [Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
            ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
            ← Complex.ofReal_add, ← Complex.ofReal_add,
            Real.mul_self_sqrt h1, Real.mul_self_sqrt h2, Real.mul_self_sqrt h3]
          have hsum' : (((m + 1 : ℕ) : ℝ) / S + (((m + 2) * (k + 2 - 1) : ℕ) : ℝ) / S) + 1 / S =
              1 := by linarith
          simpa [S, add_assoc, add_comm, add_left_comm] using congrArg Complex.ofReal hsum',
        wTopTail2_iso m k⟩

private theorem wTopTail1_maxBond : ∀ k : ℕ, (wTopTail1 k).maxBond ≤ 2
  | 0 => by
    have h1 : (wTopTail1 0).maxBond =
        max (max 2 (max 1 1))
          (RowMPO.nil : RowMPO 2 (DimVec.ones 0) (DimVec.ones 0) 1).maxBond :=
      RowMPO.maxBond_cons _ RowMPO.nil
    have h2 : (RowMPO.nil : RowMPO 2 (DimVec.ones 0) (DimVec.ones 0) 1).maxBond = 1 :=
      RowMPO.maxBond_nil
    omega
  | k + 1 => by
    have h1 : (wTopTail1 (k + 1)).maxBond =
        max (max 2 (max 1 1)) (wTopTail1 k).maxBond :=
      RowMPO.maxBond_cons _ (wTopTail1 k)
    have ih := wTopTail1_maxBond k
    omega

private theorem wTopTail2_maxBond (m : ℕ) : ∀ k : ℕ, (wTopTail2 m k).maxBond ≤ 2
  | 0 => by
    have h1 : (wTopTail2 m 0).maxBond =
        max (max 2 (max 1 2))
          (RowMPO.nil : RowMPO 2 (DimVec.ones 0) (dimConst 2 0) 1).maxBond :=
      RowMPO.maxBond_cons _ RowMPO.nil
    have h2 : (RowMPO.nil : RowMPO 2 (DimVec.ones 0) (dimConst 2 0) 1).maxBond = 1 :=
      RowMPO.maxBond_nil
    omega
  | k + 1 => by
    have h1 : (wTopTail2 m (k + 1)).maxBond =
        max (max 2 (max 1 2)) (wTopTail2 m k).maxBond :=
      RowMPO.maxBond_cons _ (wTopTail2 m k)
    have ih := wTopTail2_maxBond m k
    omega

private theorem wTopTail1_evalVec :
    ∀ (k : ℕ) (σ : Fin (k + 1) → Fin 2) (l : Fin 2),
      (wTopTail1 k).evalVec σ (DimVec.onesIdx (k + 1)) (DimVec.onesIdx (k + 1)) l =
        wColAmp (k + 1) σ l
  | 0, σ, l => by
    have h1 : (wTopTail1 0).evalVec σ (DimVec.onesIdx 1) (DimVec.onesIdx 1) l =
        (wTopLast1Site (σ 0) 0 0 *ᵥ
          (RowMPO.nil : RowMPO 2 .nil .nil 1).evalVec (σ ∘ Fin.succ) .nil .nil) l := by
      rw [DimVec.onesIdx_succ, DimVec.onesIdx_zero]
      exact RowMPO.evalVec_cons wTopLast1Site RowMPO.nil σ 0 .nil 0 .nil l
    rw [h1]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, RowMPO.evalVec_nil, mul_one,
      wTopLast1Site, Matrix.of_apply]
    fin_cases l <;> rcases fin2_eq_zero_or_one' (σ 0) with h | h <;>
      simp [wColAmp, bitWeight, h]
  | k + 1, σ, l => by
    have h1 : (wTopTail1 (k + 1)).evalVec σ (DimVec.onesIdx (k + 2)) (DimVec.onesIdx (k + 2)) l =
        (wTopTail1Site (k + 2) (σ 0) 0 0 *ᵥ
          (wTopTail1 k).evalVec (σ ∘ Fin.succ) (DimVec.onesIdx (k + 1))
            (DimVec.onesIdx (k + 1))) l := by
      rw [DimVec.onesIdx_succ]
      exact RowMPO.evalVec_cons (wTopTail1Site (k + 2)) (wTopTail1 k) σ 0 (DimVec.onesIdx (k + 1)) 0
        (DimVec.onesIdx (k + 1)) l
    rw [h1]
    simp only [Matrix.mulVec, dotProduct, wTopTail1Site, Matrix.of_apply]
    simp_rw [wTopTail1_evalVec k (σ ∘ Fin.succ)]
    have hbw : bitWeight σ = (σ 0).val + bitWeight (σ ∘ Fin.succ) := by
      simp [bitWeight, Fin.sum_univ_succ]
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hsqrt2 :
        Real.sqrt ((((k + 2 - 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ))) *
            (1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) =
          1 / Real.sqrt ((k + 2 : ℕ) : ℝ) := by
      have hc : ((k + 2 - 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by norm_cast
      rw [hc, Real.sqrt_div hk1_pos.le]
      have hne : Real.sqrt ((k + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk1_pos).ne'
      field_simp [hne]
    rw [Fin.sum_univ_two]
    rcases fin2_eq_zero_or_one' l with rfl | rfl
    · rcases fin2_eq_zero_or_one' (σ 0) with h0 | h0
      · by_cases ht : bitWeight (σ ∘ Fin.succ) = 0
        · simp [wColAmp, hbw, h0, ht]
        · have hne : bitWeight σ ≠ 0 := by omega
          simp [wColAmp, h0, ht, hne]
      · have hne : bitWeight σ ≠ 0 := by rw [hbw, h0]; simp
        simp [wColAmp, h0, hne]
    · rcases fin2_eq_zero_or_one' (σ 0) with h0 | h0
      · by_cases ht : bitWeight (σ ∘ Fin.succ) = 1
        · have hw1 : bitWeight σ = 1 := by rw [hbw, h0, ht]; simp
          simp only [wColAmp, h0, ht, hw1, one_ne_zero_fin2, ↓reduceIte, Fin.zero_ne_one,
            and_false, false_and, and_self, Nat.one_ne_zero, zero_mul, zero_add]
          rw [← Complex.ofReal_mul]
          exact congrArg Complex.ofReal hsqrt2
        · have hne : bitWeight σ ≠ 1 := by rw [hbw, h0]; simpa using ht
          simp [wColAmp, h0, ht, hne]
      · by_cases ht : bitWeight (σ ∘ Fin.succ) = 0
        · have hw1 : bitWeight σ = 1 := by rw [hbw, h0, ht]; simp
          simp only [wColAmp, h0, ht, hw1, one_ne_zero_fin2, ↓reduceIte, and_self,
            and_false, false_and, Nat.zero_ne_one, mul_one, zero_mul, add_zero]
          congr 1
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
        · have hne : bitWeight σ ≠ 1 := by rw [hbw, h0]; simp; omega
          simp [wColAmp, h0, ht, hne]

private theorem wTopTail2_sum_bondProd (m : ℕ) :
    ∀ (k : ℕ) (σ : Fin (m + 2) → Fin (k + 1) → Fin 2) (l : Fin 2),
      ∑ v : BondIdx (dimConst 2 (k + 1)),
          (wTopTail2 m k).evalVec (σ 0) (DimVec.onesIdx (k + 1)) v l *
            bondProd (fun j u_j ↦ wColAmp (m + 1) (fun i ↦ σ i.succ j) u_j) v =
        if l = 0 then (if gridWeight σ = 0 then 1 else 0)
        else if gridWeight σ = 1 then
          ((1 / Real.sqrt (((m + 2) * (k + 1) : ℕ) : ℝ) : ℝ) : ℂ) else 0
  | 0, σ, l => by
    refine (sum_topRow_mul_bondProd_single (wTopLast2Site m)
      (σ 0) (fun j u_j ↦ wColAmp (m + 1) (fun i ↦ σ i.succ j) u_j) l).trans ?_
    simp only [wTopLast2Site, Matrix.of_apply]
    have hgw : gridWeight σ = (σ 0 0).val + bitWeight (fun i : Fin (m + 1) ↦ σ i.succ 0) := by
      simp [gridWeight, bitWeight, Fin.sum_univ_succ]
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hsqrt2 :
        Real.sqrt (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) * (1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) =
          1 / Real.sqrt ((m + 2 : ℕ) : ℝ) := by
      rw [Real.sqrt_div hm1_pos.le]
      have hne : Real.sqrt ((m + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm1_pos).ne'
      field_simp [hne]
    rw [Fin.sum_univ_two]
    rcases fin2_eq_zero_or_one' l with rfl | rfl
    · rcases fin2_eq_zero_or_one' (σ 0 0) with h0 | h0
      · by_cases ht : bitWeight (fun i : Fin (m + 1) ↦ σ i.succ 0) = 0
        · simp [wColAmp, hgw, h0, ht]
        · have hne : gridWeight σ ≠ 0 := by omega
          simp [wColAmp, h0, ht, hne]
      · have hne : gridWeight σ ≠ 0 := by rw [hgw, h0]; simp
        simp [wColAmp, h0, hne]
    · rcases fin2_eq_zero_or_one' (σ 0 0) with h0 | h0
      · by_cases ht : bitWeight (fun i : Fin (m + 1) ↦ σ i.succ 0) = 1
        · have hw1 : gridWeight σ = 1 := by rw [hgw, h0, ht]; simp
          simp only [wColAmp, h0, ht, hw1, one_ne_zero_fin2, ↓reduceIte, Fin.zero_ne_one,
            and_false, false_and, and_self, Nat.one_ne_zero, zero_mul, zero_add, Nat.mul_one]
          rw [mul_comm, ← Complex.ofReal_mul]
          exact congrArg Complex.ofReal hsqrt2
        · have hne : gridWeight σ ≠ 1 := by rw [hgw, h0]; simpa using ht
          simp [wColAmp, h0, ht, hne]
      · by_cases ht : bitWeight (fun i : Fin (m + 1) ↦ σ i.succ 0) = 0
        · have hw1 : gridWeight σ = 1 := by rw [hgw, h0, ht]; simp
          simp only [wColAmp, h0, ht, hw1, one_ne_zero_fin2, ↓reduceIte, and_self,
            and_false, false_and, Nat.zero_ne_one, one_mul, zero_mul, add_zero]
          congr 1
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Nat.zero_add, Nat.mul_one]
        · have hne : gridWeight σ ≠ 1 := by rw [hgw, h0]; simp; omega
          simp [wColAmp, h0, ht, hne]
  | k + 1, σ, l => by
    refine (sum_topRow_mul_bondProd_cons (b := 2) (N := k + 1)
      (wTopTail2Site m (k + 2)) (wTopTail2 m k) (σ 0)
      (fun j u_j ↦ wColAmp (m + 1) (fun i ↦ σ i.succ j) u_j) l).trans ?_
    have hcomp :
        (fun j u_j ↦ wColAmp (m + 1) (fun i ↦ σ i.succ j) u_j) ∘ Fin.succ =
          fun j u_j ↦ wColAmp (m + 1) (fun i ↦ (fun r c ↦ σ r c.succ) i.succ j) u_j := rfl
    have hrow_comp : σ 0 ∘ Fin.succ = (fun r c ↦ σ r c.succ) 0 := rfl
    simp_rw [hcomp, hrow_comp, wTopTail2_sum_bondProd m k (fun r c ↦ σ r c.succ)]
    simp only [Matrix.mulVec, dotProduct, wTopTail2Site, Matrix.of_apply]
    set col0W := bitWeight (fun i : Fin (m + 1) ↦ σ i.succ 0)
    set tailW := gridWeight (fun (r : Fin (m + 2)) (c : Fin (k + 1)) ↦ σ r c.succ)
    have hgw : gridWeight σ = (σ 0 0).val + col0W + tailW := by
      simp only [gridWeight, bitWeight, col0W, tailW, Fin.sum_univ_succ, Finset.sum_add_distrib]
    let S : ℝ := (((m + 2) * (k + 2) : ℕ) : ℝ)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hrem_pos : (0 : ℝ) < (((m + 2) * (k + 1) : ℕ) : ℝ) := by positivity
    have hsqrt1 : Real.sqrt (1 / S) = 1 / Real.sqrt S := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hsqrt2 :
        (1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) * Real.sqrt (((m + 1 : ℕ) : ℝ) / S) =
          1 / Real.sqrt S := by
      rw [Real.sqrt_div hm1_pos.le]
      have hne : Real.sqrt ((m + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm1_pos).ne'
      field_simp [hne]
    have hsqrt3 :
        Real.sqrt ((((m + 2) * (k + 2 - 1) : ℕ) : ℝ) / S) *
            (1 / Real.sqrt (((m + 2) * (k + 1) : ℕ) : ℝ)) =
          1 / Real.sqrt S := by
      have hc : (((m + 2) * (k + 2 - 1) : ℕ) : ℝ) = (((m + 2) * (k + 1) : ℕ) : ℝ) := by norm_cast
      rw [hc, Real.sqrt_div hrem_pos.le]
      have hne : Real.sqrt (((m + 2) * (k + 1) : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hrem_pos).ne'
      field_simp [hne]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rcases fin2_eq_zero_or_one' l with rfl | rfl
    · rcases fin2_eq_zero_or_one' (σ 0 0) with h0 | h0
      · by_cases hc0 : col0W = 0 <;> by_cases ht0 : tailW = 0
        · have hg0 : gridWeight σ = 0 := by rw [hgw, h0, hc0, ht0]; simp
          simp [wColAmp, col0W, tailW, h0, hc0, ht0, hg0]
        · have hne : gridWeight σ ≠ 0 := by omega
          simp [wColAmp, col0W, tailW, h0, hc0, ht0, hne]
        · have hne : gridWeight σ ≠ 0 := by omega
          simp [wColAmp, col0W, tailW, h0, hc0, ht0, hne]
        · have hne : gridWeight σ ≠ 0 := by omega
          simp [wColAmp, col0W, tailW, h0, hc0, ht0, hne]
      · have hne : gridWeight σ ≠ 0 := by rw [hgw, h0]; simp
        simp [wColAmp, h0, hne]
    · rcases fin2_eq_zero_or_one' (σ 0 0) with h0 | h0
      · by_cases hc0 : col0W = 0
        · by_cases ht1 : tailW = 1
          · have hg1 : gridWeight σ = 1 := by rw [hgw, h0, hc0, ht1]; simp
            simp only [wColAmp, col0W, tailW, h0, hc0, ht1, hg1, one_ne_zero_fin2,
              ↓reduceIte, Fin.zero_ne_one, Nat.zero_ne_one, Nat.one_ne_zero, and_false, and_self,
              false_and, zero_mul, one_mul, add_zero, zero_add]
            rw [← Complex.ofReal_mul]
            exact congrArg Complex.ofReal hsqrt3
          · have hne : gridWeight σ ≠ 1 := by rw [hgw, h0, hc0]; simpa using ht1
            simp [wColAmp, col0W, tailW, h0, hc0, ht1, hne]
        · by_cases hc1 : col0W = 1
          · by_cases ht0 : tailW = 0
            · have hg1 : gridWeight σ = 1 := by rw [hgw, h0, hc1, ht0]; simp
              simp only [wColAmp, col0W, tailW, h0, hc1, ht0, hg1, one_ne_zero_fin2,
                ↓reduceIte, Fin.zero_ne_one, Nat.zero_ne_one, Nat.one_ne_zero, and_false, and_self,
                false_and, zero_mul, mul_one, add_zero, zero_add]
              rw [← Complex.ofReal_mul]
              exact congrArg Complex.ofReal hsqrt2
            · have hne : gridWeight σ ≠ 1 := by rw [hgw, h0, hc1]; simp; omega
              simp [wColAmp, col0W, tailW, h0, hc1, ht0, hne]
          · have hne : gridWeight σ ≠ 1 := by rw [hgw, h0]; simp; omega
            simp [wColAmp, col0W, tailW, h0, hc0, hc1, hne]
      · by_cases hc0 : col0W = 0 <;> by_cases ht0 : tailW = 0
        · have hg1 : gridWeight σ = 1 := by rw [hgw, h0, hc0, ht0]; simp
          simp only [wColAmp, col0W, tailW, h0, hc0, ht0, hg1, one_ne_zero_fin2,
            ↓reduceIte, Fin.zero_ne_one, Nat.zero_ne_one, and_false, and_self, false_and, mul_zero,
            one_mul, mul_one, add_zero]
          exact congrArg Complex.ofReal hsqrt1
        · have hne : gridWeight σ ≠ 1 := by rw [hgw, h0]; simp; omega
          simp [wColAmp, col0W, tailW, h0, hc0, ht0, hne]
        · have hne : gridWeight σ ≠ 1 := by rw [hgw, h0]; simp; omega
          simp [wColAmp, col0W, tailW, h0, hc0, ht0, hne]
        · have hne : gridWeight σ ≠ 1 := by rw [hgw, h0]; simp; omega
          simp [wColAmp, col0W, tailW, h0, hc0, ht0, hne]

/-- Explicit exact bond-dimension-2 2D isoTNS for the `(M + 1) × (N + 1)` W-state (`eq:W`). -/
noncomputable def wIsoTNS : (M N : ℕ) → PEPS (M + 1) (N + 1) 2
  | 0, 0 =>
    .cons (.cons (fun σ _ _ ↦ Matrix.of fun _ _ ↦ wTopLast1Site σ 0 0 1 0) .nil) .nil
  | 0, N + 1 =>
    .cons (.cons (fun σ _ _ ↦ Matrix.of fun _ r ↦ wTopTail1Site (N + 2) σ 0 0 1 r)
      (wTopTail1 N)) .nil
  | m + 1, 0 =>
    .cons (.cons (fun σ _ b ↦ Matrix.of fun _ _ ↦ wTopLast2Site m σ 0 b 1 0) .nil)
      (wLowerGrid m 1)
  | m + 1, N + 1 =>
    .cons (.cons (fun σ _ b ↦ Matrix.of fun _ r ↦ wTopTail2Site m (N + 2) σ 0 b 1 r)
      (wTopTail2 m N)) (wLowerGrid m (N + 2))

/-- `wIsoTNS M N` is a valid 2D isoTNS for all lattice dimensions `M, N`. -/
theorem wIsoTNS_isIsoTNS : ∀ M N : ℕ, (wIsoTNS M N).IsIsoTNS
  | 0, 0 => (PEPSGrid.isIsoTNS_cons _ _ _).mpr
      ⟨RowMPO.isAllUpLeftIsometric_nil, PEPSGrid.isAllUpLeftIsometric_nil⟩
  | 0, N + 1 => (PEPSGrid.isIsoTNS_cons _ _ _).mpr
      ⟨wTopTail1_iso N, PEPSGrid.isAllUpLeftIsometric_nil⟩
  | m + 1, 0 => (PEPSGrid.isIsoTNS_cons _ _ _).mpr
      ⟨RowMPO.isAllUpLeftIsometric_nil, wLowerGrid_iso m 1⟩
  | m + 1, N + 1 => (PEPSGrid.isIsoTNS_cons _ _ _).mpr
      ⟨wTopTail2_iso m N, wLowerGrid_iso m (N + 2)⟩

/-- `wIsoTNS M N` has maximum bond dimension at most `2`, independent of `M, N` (`main.tex`:721). -/
theorem wIsoTNS_maxBond_le_two : ∀ M N : ℕ, (wIsoTNS M N).maxBond ≤ 2
  | 0, 0 => by
    let topRow : RowMPO 2 (DimVec.ones 1) (DimVec.ones 1) 1 :=
      .cons (fun σ _ _ ↦ Matrix.of fun _ _ ↦ wTopLast1Site σ 0 0 1 0) .nil
    have h1 : (wIsoTNS 0 0).maxBond =
        max topRow.maxBond (PEPSGrid.nil : PEPSGrid 2 1 0 (DimVec.ones 1)).maxBond :=
      PEPSGrid.maxBond_cons topRow PEPSGrid.nil
    have h2 : topRow.maxBond =
        max (max 1 (max 1 1)) (RowMPO.nil : RowMPO 2 .nil .nil 1).maxBond :=
      RowMPO.maxBond_cons _ RowMPO.nil
    have h3 : (RowMPO.nil : RowMPO 2 .nil .nil 1).maxBond = 1 := RowMPO.maxBond_nil
    have h4 : (PEPSGrid.nil : PEPSGrid 2 1 0 (DimVec.ones 1)).maxBond = 1 := PEPSGrid.maxBond_nil
    omega
  | 0, N + 1 => by
    let topRow : RowMPO 2 (DimVec.ones (N + 2)) (DimVec.ones (N + 2)) 1 :=
      .cons (fun σ _ _ ↦ Matrix.of fun _ r ↦ wTopTail1Site (N + 2) σ 0 0 1 r) (wTopTail1 N)
    have h1 : (wIsoTNS 0 (N + 1)).maxBond =
        max topRow.maxBond (PEPSGrid.nil : PEPSGrid 2 (N + 2) 0 (DimVec.ones (N + 2))).maxBond :=
      PEPSGrid.maxBond_cons topRow PEPSGrid.nil
    have h2 : topRow.maxBond = max (max 1 (max 1 1)) (wTopTail1 N).maxBond :=
      RowMPO.maxBond_cons _ (wTopTail1 N)
    have h3 : (PEPSGrid.nil : PEPSGrid 2 (N + 2) 0 (DimVec.ones (N + 2))).maxBond = 1 :=
      PEPSGrid.maxBond_nil
    have h4 := wTopTail1_maxBond N
    omega
  | m + 1, 0 => by
    let topRow : RowMPO 2 (DimVec.ones 1) (dimConst 2 1) 1 :=
      .cons (fun σ _ b ↦ Matrix.of fun _ _ ↦ wTopLast2Site m σ 0 b 1 0) RowMPO.nil
    have h1 : (wIsoTNS (m + 1) 0).maxBond = max topRow.maxBond (wLowerGrid m 1).maxBond :=
      PEPSGrid.maxBond_cons topRow (wLowerGrid m 1)
    have h2 : topRow.maxBond =
        max (max 1 (max 1 2)) (RowMPO.nil : RowMPO 2 .nil .nil 1).maxBond :=
      RowMPO.maxBond_cons _ RowMPO.nil
    have h3 : (RowMPO.nil : RowMPO 2 .nil .nil 1).maxBond = 1 := RowMPO.maxBond_nil
    have h4 := wLowerGrid_maxBond m 1
    omega
  | m + 1, N + 1 => by
    let topRow : RowMPO 2 (DimVec.ones (N + 2)) (dimConst 2 (N + 2)) 1 :=
      .cons (fun σ _ b ↦ Matrix.of fun _ r ↦ wTopTail2Site m (N + 2) σ 0 b 1 r) (wTopTail2 m N)
    have h1 : (wIsoTNS (m + 1) (N + 1)).maxBond =
        max topRow.maxBond (wLowerGrid m (N + 2)).maxBond :=
      PEPSGrid.maxBond_cons topRow (wLowerGrid m (N + 2))
    have h2 : topRow.maxBond = max (max 1 (max 1 2)) (wTopTail2 m N).maxBond :=
      RowMPO.maxBond_cons _ (wTopTail2 m N)
    have h3 := wTopTail2_maxBond m N
    have h4 := wLowerGrid_maxBond m (N + 2)
    omega

/-- `wIsoTNS M N` evaluates to the exact W-state amplitude `wAmplitude M N` on every basis state. -/
theorem wIsoTNS_eval :
    ∀ (M N : ℕ) (σ : Fin (M + 1) → Fin (N + 1) → Fin 2),
      (wIsoTNS M N).eval σ = wAmplitude M N σ
  | 0, 0, σ => by
    let topRow : RowMPO 2 (DimVec.ones 1) (DimVec.ones 1) 1 :=
      .cons (fun σ _ _ ↦ Matrix.of fun _ _ ↦ wTopLast1Site σ 0 0 1 0) .nil
    have h1 : (wIsoTNS 0 0).eval σ =
        ∑ b : BondIdx (DimVec.ones 1),
          topRow.eval (σ 0) (DimVec.onesIdx 1) b *
            (PEPSGrid.nil : PEPSGrid 2 1 0 (DimVec.ones 1)).evalVec (σ ∘ Fin.succ) b :=
      (PEPSGrid.eval_eq _ _).trans (PEPSGrid.evalVec_cons topRow PEPSGrid.nil σ (DimVec.onesIdx 1))
    rw [h1]
    have hsum :
        ∑ b : BondIdx (DimVec.ones 1),
            topRow.eval (σ 0) (DimVec.onesIdx 1) b *
              (PEPSGrid.nil : PEPSGrid 2 1 0 (DimVec.ones 1)).evalVec (σ ∘ Fin.succ) b =
          topRow.eval (σ 0) (DimVec.onesIdx 1) (DimVec.onesIdx 1) := by
      rw [Finset.sum_eq_single (DimVec.onesIdx 1)]
      · rw [PEPSGrid.evalVec_nil, mul_one]
      · intro b _ hne; exact absurd (DimVec.eq_onesIdx b) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    have htop : topRow.eval (σ 0) (DimVec.onesIdx 1) (DimVec.onesIdx 1) =
        ((Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ wTopLast1Site (σ 0 0) 0 0 1 0) *ᵥ
          (RowMPO.nil : RowMPO 2 .nil .nil 1).evalVec (σ 0 ∘ Fin.succ) .nil .nil) 0 := by
      rw [RowMPO.eval_eq, DimVec.onesIdx_succ, DimVec.onesIdx_zero]
      exact RowMPO.evalVec_cons _ RowMPO.nil (σ 0) 0 .nil 0 .nil 0
    have ht1 : (wTopTail1 0).evalVec (σ 0) (DimVec.onesIdx 1) (DimVec.onesIdx 1) 1 =
        (wTopLast1Site (σ 0 0) 0 0 *ᵥ
          (RowMPO.nil : RowMPO 2 .nil .nil 1).evalVec (σ 0 ∘ Fin.succ) .nil .nil) 1 := by
      rw [DimVec.onesIdx_succ, DimVec.onesIdx_zero]
      exact RowMPO.evalVec_cons wTopLast1Site RowMPO.nil (σ 0) 0 .nil 0 .nil 1
    have hw : wTopLast1Site (σ 0 0) 0 0 1 0 = wColAmp 1 (σ 0) 1 := by
      have h0 := wTopTail1_evalVec 0 (σ 0) 1
      rw [ht1] at h0
      simpa [Matrix.mulVec, dotProduct, RowMPO.evalVec_nil] using h0
    rw [hsum, htop]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, RowMPO.evalVec_nil, mul_one,
      Matrix.of_apply]
    have hgw : gridWeight σ = bitWeight (σ 0) := by simp [gridWeight]
    rw [hw]
    simp [wColAmp, wAmplitude, hgw]
  | 0, N + 1, σ => by
    let topRow : RowMPO 2 (DimVec.ones (N + 2)) (DimVec.ones (N + 2)) 1 :=
      .cons (fun σ _ _ ↦ Matrix.of fun _ r ↦ wTopTail1Site (N + 2) σ 0 0 1 r) (wTopTail1 N)
    have h1 : (wIsoTNS 0 (N + 1)).eval σ =
        ∑ b : BondIdx (DimVec.ones (N + 2)),
          topRow.eval (σ 0) (DimVec.onesIdx (N + 2)) b *
            (PEPSGrid.nil : PEPSGrid 2 (N + 2) 0 (DimVec.ones (N + 2))).evalVec (σ ∘ Fin.succ) b :=
      (PEPSGrid.eval_eq _ _).trans
        (PEPSGrid.evalVec_cons topRow PEPSGrid.nil σ (DimVec.onesIdx (N + 2)))
    rw [h1]
    have hsum :
        ∑ b : BondIdx (DimVec.ones (N + 2)),
            topRow.eval (σ 0) (DimVec.onesIdx (N + 2)) b *
              (PEPSGrid.nil : PEPSGrid 2 (N + 2) 0 (DimVec.ones (N + 2))).evalVec
                (σ ∘ Fin.succ) b =
          topRow.eval (σ 0) (DimVec.onesIdx (N + 2)) (DimVec.onesIdx (N + 2)) := by
      rw [Finset.sum_eq_single (DimVec.onesIdx (N + 2))]
      · rw [PEPSGrid.evalVec_nil, mul_one]
      · intro b _ hne; exact absurd (DimVec.eq_onesIdx b) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    have htop : topRow.eval (σ 0) (DimVec.onesIdx (N + 2)) (DimVec.onesIdx (N + 2)) =
        ((Matrix.of fun (_ : Fin 1) r ↦ wTopTail1Site (N + 2) (σ 0 0) 0 0 1 r) *ᵥ
          (wTopTail1 N).evalVec (σ 0 ∘ Fin.succ) (DimVec.onesIdx (N + 1))
            (DimVec.onesIdx (N + 1))) 0 := by
      rw [RowMPO.eval_eq, DimVec.onesIdx_succ]
      exact RowMPO.evalVec_cons _ (wTopTail1 N) (σ 0) 0 (DimVec.onesIdx (N + 1)) 0
        (DimVec.onesIdx (N + 1)) 0
    have ht1 : (wTopTail1 (N + 1)).evalVec (σ 0) (DimVec.onesIdx (N + 2))
          (DimVec.onesIdx (N + 2)) 1 =
        (wTopTail1Site (N + 2) (σ 0 0) 0 0 *ᵥ
          (wTopTail1 N).evalVec (σ 0 ∘ Fin.succ) (DimVec.onesIdx (N + 1))
            (DimVec.onesIdx (N + 1))) 1 := by
      rw [DimVec.onesIdx_succ]
      exact RowMPO.evalVec_cons (wTopTail1Site (N + 2)) (wTopTail1 N) (σ 0) 0
        (DimVec.onesIdx (N + 1)) 0 (DimVec.onesIdx (N + 1)) 1
    have heq :
        ((Matrix.of fun (_ : Fin 1) r ↦ wTopTail1Site (N + 2) (σ 0 0) 0 0 1 r) *ᵥ
            (wTopTail1 N).evalVec (σ 0 ∘ Fin.succ) (DimVec.onesIdx (N + 1))
              (DimVec.onesIdx (N + 1))) 0 =
          wColAmp (N + 2) (σ 0) 1 := by
      have h0 := wTopTail1_evalVec (N + 1) (σ 0) 1
      rw [ht1] at h0
      simpa [Matrix.mulVec, dotProduct] using h0
    have hgw : gridWeight σ = bitWeight (σ 0) := by simp [gridWeight]
    rw [hsum, htop, heq]
    unfold wColAmp wAmplitude
    rw [hgw, ite_eq_right one_ne_zero_fin2]
    by_cases hw : bitWeight (σ 0) = 1
    · rw [ite_eq_left hw, ite_eq_left hw]; push_cast; ring_nf
    · rw [ite_eq_right hw, ite_eq_right hw]
  | m + 1, 0, σ => by
    let topRow : RowMPO 2 (DimVec.ones 1) (dimConst 2 1) 1 :=
      .cons (fun σ _ b ↦ Matrix.of fun _ _ ↦ wTopLast2Site m σ 0 b 1 0) RowMPO.nil
    have h1 : (wIsoTNS (m + 1) 0).eval σ =
        ∑ b : BondIdx (dimConst 2 1),
          topRow.eval (σ 0) (DimVec.onesIdx 1) b *
            (wLowerGrid m 1).evalVec (σ ∘ Fin.succ) b :=
      (PEPSGrid.eval_eq _ _).trans
        (PEPSGrid.evalVec_cons topRow (wLowerGrid m 1) σ (DimVec.onesIdx 1))
    rw [h1]
    simp_rw [wLowerGrid_evalVec m 1 (σ ∘ Fin.succ), RowMPO.eval_eq]
    refine (sum_topRow_mul_bondProd_single
      (fun σ _ b ↦ Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ wTopLast2Site m σ 0 b 1 0)
      (σ 0) (fun j u_j ↦ wColAmp (m + 1) (fun i ↦ σ i.succ j) u_j) 0).trans ?_
    have h3 := wTopTail2_sum_bondProd m 0 σ 1
    have h4 := sum_topRow_mul_bondProd_single (wTopLast2Site m)
      (σ 0) (fun j u_j ↦ wColAmp (m + 1) (fun i ↦ σ i.succ j) u_j) 1
    have h3' :
        ∑ b₀ : Fin 2,
            wColAmp (m + 1) (fun i ↦ σ i.succ 0) b₀ * wTopLast2Site m (σ 0 0) 0 b₀ 1 0 =
          if gridWeight σ = 1 then ((1 / Real.sqrt (((m + 2) * 1 : ℕ) : ℝ) : ℝ) : ℂ) else 0 := by
      rw [ite_eq_right one_ne_zero_fin2] at h3
      exact h4.symm.trans h3
    have heq :
        ∑ b₀ : Fin 2,
            wColAmp (m + 1) (fun i ↦ σ i.succ 0) b₀ *
              (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ wTopLast2Site m (σ 0 0) 0 b₀ 1 0) 0 0 =
          if gridWeight σ = 1 then ((1 / Real.sqrt (((m + 2) * 1 : ℕ) : ℝ) : ℝ) : ℂ) else 0 := by
      simpa using h3'
    rw [heq]
    unfold wAmplitude
    by_cases hw : gridWeight σ = 1
    · rw [ite_eq_left hw, ite_eq_left hw]; push_cast; ring_nf
    · rw [ite_eq_right hw, ite_eq_right hw]
  | m + 1, N + 1, σ => by
    let topRow : RowMPO 2 (DimVec.ones (N + 2)) (dimConst 2 (N + 2)) 1 :=
      .cons (fun σ _ b ↦ Matrix.of fun _ r ↦ wTopTail2Site m (N + 2) σ 0 b 1 r) (wTopTail2 m N)
    have h1 : (wIsoTNS (m + 1) (N + 1)).eval σ =
        ∑ b : BondIdx (dimConst 2 (N + 2)),
          topRow.eval (σ 0) (DimVec.onesIdx (N + 2)) b *
            (wLowerGrid m (N + 2)).evalVec (σ ∘ Fin.succ) b :=
      (PEPSGrid.eval_eq _ _).trans
        (PEPSGrid.evalVec_cons topRow (wLowerGrid m (N + 2)) σ (DimVec.onesIdx (N + 2)))
    rw [h1]
    simp_rw [wLowerGrid_evalVec m (N + 2) (σ ∘ Fin.succ), RowMPO.eval_eq]
    refine (sum_topRow_mul_bondProd_cons (b := 2) (N := N + 1)
      (fun σ _ b ↦ Matrix.of fun (_ : Fin 1) r ↦ wTopTail2Site m (N + 2) σ 0 b 1 r)
      (wTopTail2 m N) (σ 0) (fun j u_j ↦ wColAmp (m + 1) (fun i ↦ σ i.succ j) u_j) 0).trans ?_
    have h3 := wTopTail2_sum_bondProd m (N + 1) σ 1
    have h4 := sum_topRow_mul_bondProd_cons (b := 2) (N := N + 1)
      (wTopTail2Site m (N + 2)) (wTopTail2 m N) (σ 0)
      (fun j u_j ↦ wColAmp (m + 1) (fun i ↦ σ i.succ j) u_j) 1
    have h3' :
        ∑ b₀ : Fin 2,
            wColAmp (m + 1) (fun i ↦ σ i.succ 0) b₀ *
              (wTopTail2Site m (N + 2) (σ 0 0) 0 b₀ *ᵥ
                fun r ↦ ∑ vR : BondIdx (dimConst 2 (N + 1)),
                  (wTopTail2 m N).evalVec (σ 0 ∘ Fin.succ) (DimVec.onesIdx (N + 1)) vR r *
                    bondProd ((fun j u_j ↦ wColAmp (m + 1) (fun i ↦ σ i.succ j) u_j) ∘ Fin.succ)
                      vR) 1 =
          if gridWeight σ = 1 then
            ((1 / Real.sqrt (((m + 2) * (N + 2) : ℕ) : ℝ) : ℝ) : ℂ) else 0 := by
      rw [ite_eq_right one_ne_zero_fin2] at h3
      exact h4.symm.trans h3
    have heq :
        ∑ b₀ : Fin 2,
            wColAmp (m + 1) (fun i ↦ σ i.succ 0) b₀ *
              ((Matrix.of fun (_ : Fin 1) r ↦ wTopTail2Site m (N + 2) (σ 0 0) 0 b₀ 1 r) *ᵥ
                fun r ↦ ∑ vR : BondIdx (dimConst 2 (N + 1)),
                  (wTopTail2 m N).evalVec (σ 0 ∘ Fin.succ) (DimVec.onesIdx (N + 1)) vR r *
                    bondProd ((fun j u_j ↦ wColAmp (m + 1) (fun i ↦ σ i.succ j) u_j) ∘ Fin.succ)
                      vR) 0 =
          if gridWeight σ = 1 then
            ((1 / Real.sqrt (((m + 2) * (N + 2) : ℕ) : ℝ) : ℝ) : ℂ) else 0 := by
      simpa [Matrix.mulVec, dotProduct] using h3'
    rw [heq]
    unfold wAmplitude
    by_cases hw : gridWeight σ = 1
    · rw [ite_eq_left hw, ite_eq_left hw]; push_cast; ring_nf
    · rw [ite_eq_right hw, ite_eq_right hw]

/-- The state vector of `wIsoTNS M N` equals `wState M N`. -/
theorem wIsoTNS_state_eq (M N : ℕ) : (wIsoTNS M N).state = wState M N := by
  ext σ
  rw [PEPSGrid.state_apply, wIsoTNS_eval]
  rfl

/-- `wIsoTNS M N` has unit Euclidean norm. -/
theorem wIsoTNS_norm (M N : ℕ) : ‖(wIsoTNS M N).state‖ = 1 := by
  rw [wIsoTNS_state_eq, wState_norm]

/-- **Section 4.2 W-state benchmark (`main.tex`, line 721)**: exact Algorithm 4 sampling of
`wIsoTNS M N` yields zero KL divergence from the analytical W-state Born distribution. -/
theorem wIsoTNS_sample_klDiv_eq_zero (M N : ℕ) :
    klDivReal ((wIsoTNS M N).isoSamplePMF (wIsoTNS_isIsoTNS M N) (wIsoTNS_norm M N))
      (Cslib.Quantum.measure (wState M N) (wState_norm M N)) = 0 := by
  have h := isoSamplePMF_klDiv_eq_zero (wIsoTNS M N) (wIsoTNS_isIsoTNS M N) (wIsoTNS_norm M N)
  have hmeas : Cslib.Quantum.measure (wIsoTNS M N).state (wIsoTNS_norm M N) =
      Cslib.Quantum.measure (wState M N) (wState_norm M N) := by
    congr 1; exact wIsoTNS_state_eq M N
  rwa [hmeas] at h

/-- **Section 4.3 W-state top-$K$ benchmark (`main.tex`, line 744, Figure 5 right)**: for any
`K ≥ (M + 1) * (N + 1)`, Algorithm 6 recovers the entire W-state distribution with identically
zero KL divergence. -/
theorem wIsoTNS_topK_klDiv_eq_zero (M N K : ℕ) (hK : (M + 1) * (N + 1) ≤ K) :
    have hCard :
        (Finset.univ.filter fun σ : Fin (M + 1) → Fin (N + 1) → Fin 2 ↦
          0 < (wIsoTNS M N).bornProb σ).card ≤ K := by
      have hcard_eq :
          (Finset.univ.filter fun σ : Fin (M + 1) → Fin (N + 1) → Fin 2 ↦
            0 < (wIsoTNS M N).bornProb σ).card = (M + 1) * (N + 1) := by
        simpa only [PEPSGrid.bornProb_eq, wIsoTNS_eval] using w_support_card M N
      omega
    klDivReal (topKResultPMF K (wIsoTNS M N) (wIsoTNS_isIsoTNS M N) (wIsoTNS_norm M N) hCard)
      (Cslib.Quantum.measure (wState M N) (wState_norm M N)) = 0 := by
  intro hCard
  have h := isoTopK_klDiv_eq_zero K (wIsoTNS M N) (wIsoTNS_isIsoTNS M N) (wIsoTNS_norm M N) hCard
  have hmeas : Cslib.Quantum.measure (wIsoTNS M N).state (wIsoTNS_norm M N) =
      Cslib.Quantum.measure (wState M N) (wState_norm M N) := by
    congr 1; exact wIsoTNS_state_eq M N
  rwa [hmeas] at h

/-! ### Part 2: Exact Hyperspherical W-State Amplitude-Shifting Quantum Circuit (`main.tex`:673) -/

/-- Controlled-$Y$ rotation gate `C₁ R_{Y₂}(θ)` on two qubits (`main.tex`, line 673):
acts as identity when qubit 1 is `|0⟩` and as `R_Y(θ)` on qubit 2 when qubit 1 is `|1⟩`. -/
noncomputable def ctrlRY (θ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a b ↦
    if a.1 = 0 ∧ b.1 = 0 then (if a.2 = b.2 then 1 else 0)
    else if a.1 = 1 ∧ b.1 = 1 then
      if a.2 = 0 ∧ b.2 = 0 then ((Real.cos (θ / 2) : ℝ) : ℂ)
      else if a.2 = 0 ∧ b.2 = 1 then ((-Real.sin (θ / 2) : ℝ) : ℂ)
      else if a.2 = 1 ∧ b.2 = 0 then ((Real.sin (θ / 2) : ℝ) : ℂ)
      else ((Real.cos (θ / 2) : ℝ) : ℂ)
    else 0

/-- Reversed CNOT gate `C₂ X₁` (`main.tex`, line 673): flips qubit 1 when qubit 2 is `|1⟩`. -/
def revCNOT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a b ↦
    if a.2 = b.2 ∧ (if b.2 = 0 then a.1 = b.1 else a.1 ≠ b.1) then 1 else 0

/-- Two-qubit amplitude-shifting gate `G(θ) = (C₂ X₁)(C₁ R_{Y₂}(θ))` (`main.tex`, line 673). -/
noncomputable def ampShiftGate (θ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  revCNOT * ctrlRY θ

/-- `ctrlRY θ` is unitary (`(ctrlRY θ)ᴴ * ctrlRY θ = 1`). -/
theorem ctrlRY_unitary (θ : ℝ) : (ctrlRY θ)ᴴ * ctrlRY θ = 1 := by
  have htrig : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  rcases fin2_eq_zero_or_one' a1 with rfl | rfl <;>
    rcases fin2_eq_zero_or_one' a2 with rfl | rfl <;>
    rcases fin2_eq_zero_or_one' b1 with rfl | rfl <;>
    rcases fin2_eq_zero_or_one' b2 with rfl | rfl <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ctrlRY,
      Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.star_def,
      Complex.conj_ofReal, Prod.mk.injEq, Fin.zero_ne_one, one_ne_zero_fin2,
      and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, map_zero, map_one]
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    simpa [sq] using congrArg Complex.ofReal htrig
  · push_cast; ring
  · push_cast; ring
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    have h' : (-Real.sin (θ / 2)) * (-Real.sin (θ / 2)) +
        Real.cos (θ / 2) * Real.cos (θ / 2) = 1 := by
      nlinarith [htrig]
    simpa using congrArg Complex.ofReal h'

/-- `revCNOT` is unitary (`revCNOTᴴ * revCNOT = 1`). -/
theorem revCNOT_unitary : revCNOTᴴ * revCNOT = 1 := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, revCNOT,
      Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The amplitude-shifting gate `ampShiftGate θ = (C₂ X₁)(C₁ R_{Y₂}(θ))` is unitary. -/
theorem ampShiftGate_unitary (θ : ℝ) : (ampShiftGate θ)ᴴ * ampShiftGate θ = 1 := by
  rw [ampShiftGate, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc revCNOTᴴ revCNOT, revCNOT_unitary, Matrix.one_mul, ctrlRY_unitary]

/-- Action of `ampShiftGate θ` on the vacuum basis state `|0, 0⟩`: leaves `|0, 0⟩` invariant. -/
theorem ampShiftGate_apply_00 (θ : ℝ) (a : Fin 2 × Fin 2) :
    ampShiftGate θ a (0, 0) = if a = (0, 0) then 1 else 0 := by
  rcases a with ⟨a1, a2⟩
  fin_cases a1 <;> fin_cases a2 <;>
    simp [ampShiftGate, Matrix.mul_apply, revCNOT, ctrlRY, Fintype.sum_prod_type]

/-- Action of `ampShiftGate θ` on `|1, 0⟩` (`main.tex`, line 673):
`ampShiftGate θ |1, 0⟩ = cos(θ/2) |1, 0⟩ + sin(θ/2) |0, 1⟩`. -/
theorem ampShiftGate_apply_10 (θ : ℝ) (a : Fin 2 × Fin 2) :
    ampShiftGate θ a (1, 0) =
      if a = (1, 0) then ((Real.cos (θ / 2) : ℝ) : ℂ)
      else if a = (0, 1) then ((Real.sin (θ / 2) : ℝ) : ℂ)
      else 0 := by
  rcases a with ⟨a1, a2⟩
  fin_cases a1 <;> fin_cases a2 <;>
    simp [ampShiftGate, Matrix.mul_apply, revCNOT, ctrlRY, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Apply a two-qubit gate `G` to adjacent qubits `(k, k + 1)` of an `n`-qubit state vector `ψ`. -/
def applyAdjTwoQubitGate {n : ℕ} (k : ℕ) (hk : k + 1 < n)
    (G : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (ψ : (Fin n → Fin 2) → ℂ)
    (σ : Fin n → Fin 2) : ℂ :=
  let i0 : Fin n := ⟨k, by omega⟩
  let i1 : Fin n := ⟨k + 1, hk⟩
  ∑ ab : Fin 2 × Fin 2,
    G (σ i0, σ i1) ab * ψ (Function.update (Function.update σ i0 ab.1) i1 ab.2)

/-- Standard 1D single-excitation basis vector `|0^{⊗j} 1 0^{⊗(n-1-j)}⟩`. -/
def singleExcitation1D {n : ℕ} (j : Fin n) : Fin n → Fin 2 :=
  fun i ↦ if i = j then 1 else 0

/-- State after applying the first `k` amplitude-shifting gates of the serial W-state preparation
circuit (`main.tex`, line 673) with angles `θ_i = 2 arccos(√(1 / (n - i)))`. -/
noncomputable def wCircuitPrefix {n : ℕ} (hn : 1 ≤ n) :
    (k : ℕ) → k ≤ n - 1 → (Fin n → Fin 2) → ℂ
  | 0, _, σ => if σ = singleExcitation1D ⟨0, by omega⟩ then 1 else 0
  | k + 1, hk, σ =>
    let θ := 2 * Real.arccos (Real.sqrt (1 / ((n - k : ℕ) : ℝ)))
    applyAdjTwoQubitGate k (by omega) (ampShiftGate θ) (wCircuitPrefix hn k (by omega)) σ

/-- Full serial W-state preparation circuit (`n - 1` gates for `0 ≤ i ≤ n - 2`, `main.tex`:673). -/
noncomputable def wCircuitState (n : ℕ) (hn : 1 ≤ n) : (Fin n → Fin 2) → ℂ :=
  wCircuitPrefix hn (n - 1) le_rfl

private theorem wCircuitPrefix_eq {n : ℕ} (hn : 1 ≤ n) :
    ∀ (k : ℕ) (hk : k ≤ n - 1) (σ : Fin n → Fin 2),
      wCircuitPrefix hn k hk σ =
        if ∃ j : Fin n, j.val < k ∧ σ = singleExcitation1D j then
          ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ)
        else if σ = singleExcitation1D ⟨k, by omega⟩ then
          ((Real.sqrt (((n - k : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ)
        else 0
  | 0, _, σ => by
    simp only [wCircuitPrefix, Nat.not_lt_zero, false_and, exists_false, ↓reduceIte, Nat.sub_zero]
    have hdiv : ((n : ℝ) / (n : ℝ)) = 1 := div_self (by positivity)
    rw [hdiv, Real.sqrt_one, Complex.ofReal_one]
  | k + 1, hk, σ => by
    let θ := 2 * Real.arccos (Real.sqrt (1 / ((n - k : ℕ) : ℝ)))
    let i0 : Fin n := ⟨k, by omega⟩
    let i1 : Fin n := ⟨k + 1, by omega⟩
    have hi01 : i0 ≠ i1 := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
    have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
    have harg_le1 : Real.sqrt (1 / ((n - k : ℕ) : ℝ)) ≤ 1 := by
      rw [Real.sqrt_le_one]
      have h1 : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - k)
      exact (div_le_one hnk_pos).mpr h1
    have hcos : Real.cos (θ / 2) = Real.sqrt (1 / ((n - k : ℕ) : ℝ)) := by
      have hhalf : θ / 2 = Real.arccos (Real.sqrt (1 / ((n - k : ℕ) : ℝ))) := by
        dsimp only [θ]; ring
      rw [hhalf, Real.cos_arccos (by linarith [Real.sqrt_nonneg (1 / ((n - k : ℕ) : ℝ))]) harg_le1]
    have hsin : Real.sin (θ / 2) = Real.sqrt (((n - (k + 1) : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) := by
      have hhalf : θ / 2 = Real.arccos (Real.sqrt (1 / ((n - k : ℕ) : ℝ))) := by
        dsimp only [θ]; ring
      rw [hhalf, Real.sin_arccos, Real.sq_sqrt (by positivity)]
      congr 1
      have hsub : ((n - (k + 1) : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) - 1 := by
        have h : n - (k + 1) = (n - k) - 1 := by omega
        rw [h, Nat.cast_sub (by omega)]
        simp
      rw [hsub]
      field_simp [hnk_pos.ne']
    have hmul_cos :
        Real.cos (θ / 2) * Real.sqrt (((n - k : ℕ) : ℝ) / (n : ℝ)) = 1 / Real.sqrt (n : ℝ) := by
      rw [hcos, ← Real.sqrt_mul (by positivity), one_div_mul_eq_div,
        div_div, mul_comm (n : ℝ) ((n - k : ℕ) : ℝ), ← div_div,
        div_self hnk_pos.ne', Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hmul_sin :
        Real.sin (θ / 2) * Real.sqrt (((n - k : ℕ) : ℝ) / (n : ℝ)) =
          Real.sqrt (((n - (k + 1) : ℕ) : ℝ) / (n : ℝ)) := by
      rw [hsin, ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [hnk_pos.ne']
    change applyAdjTwoQubitGate k (by omega) (ampShiftGate θ)
      (wCircuitPrefix hn k (by omega)) σ = _
    unfold applyAdjTwoQubitGate
    simp_rw [wCircuitPrefix_eq hn k (by omega)]
    have hupd_eq : ∀ (ab : Fin 2 × Fin 2),
        Function.update (Function.update σ i0 ab.1) i1 ab.2 =
          singleExcitation1D i0 → ab = (1, 0) := by
      intro ⟨a, b⟩ h
      have h0 : a = 1 := by
        simpa [Function.update_of_ne hi01, singleExcitation1D] using congrFun h i0
      have h1 : b = 0 := by
        simpa [singleExcitation1D, hi01.symm] using congrFun h i1
      exact Prod.ext h0 h1
    have hupd_lt : ∀ (ab : Fin 2 × Fin 2) (j : Fin n), j.val < k →
        Function.update (Function.update σ i0 ab.1) i1 ab.2 =
          singleExcitation1D j → ab = (0, 0) := by
      intro ⟨a, b⟩ j hj h
      have hji0 : i0 ≠ j := fun heq ↦ by
        have := congrArg Fin.val heq; dsimp only [i0] at this; omega
      have hji1 : i1 ≠ j := fun heq ↦ by
        have := congrArg Fin.val heq; dsimp only [i1] at this; omega
      have h0 : a = 0 := by
        simpa [Function.update_of_ne hi01, singleExcitation1D, hji0] using congrFun h i0
      have h1 : b = 0 := by
        simpa [singleExcitation1D, hji1] using congrFun h i1
      exact Prod.ext h0 h1
    have hsum2 :
        ∑ ab : Fin 2 × Fin 2,
            ampShiftGate θ (σ i0, σ i1) ab *
              (if ∃ j : Fin n, j.val < k ∧
                    Function.update (Function.update σ i0 ab.1) i1 ab.2 = singleExcitation1D j then
                  ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ)
                else if Function.update (Function.update σ i0 ab.1) i1 ab.2 =
                    singleExcitation1D i0 then
                  ((Real.sqrt (((n - k : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ)
                else 0) =
          ampShiftGate θ (σ i0, σ i1) (0, 0) *
              (if ∃ j : Fin n, j.val < k ∧
                    Function.update (Function.update σ i0 0) i1 0 = singleExcitation1D j then
                  ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ)
                else 0) +
          ampShiftGate θ (σ i0, σ i1) (1, 0) *
              (if Function.update (Function.update σ i0 1) i1 0 = singleExcitation1D i0 then
                  ((Real.sqrt (((n - k : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ)
                else 0) := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have h00_ne : Function.update (Function.update σ i0 0) i1 0 ≠ singleExcitation1D i0 := by
        intro h
        have := congrFun h i0
        simp [Function.update_of_ne hi01, singleExcitation1D] at this
      have h01_lt : ¬∃ j : Fin n, j.val < k ∧
          Function.update (Function.update σ i0 0) i1 1 = singleExcitation1D j := by
        rintro ⟨j, hj, h⟩; exact absurd (hupd_lt (0, 1) j hj h) (by decide)
      have h01_ne : Function.update (Function.update σ i0 0) i1 1 ≠ singleExcitation1D i0 := by
        intro h; exact absurd (hupd_eq (0, 1) h) (by decide)
      have h10_lt : ¬∃ j : Fin n, j.val < k ∧
          Function.update (Function.update σ i0 1) i1 0 = singleExcitation1D j := by
        rintro ⟨j, hj, h⟩; exact absurd (hupd_lt (1, 0) j hj h) (by decide)
      have h11_lt : ¬∃ j : Fin n, j.val < k ∧
          Function.update (Function.update σ i0 1) i1 1 = singleExcitation1D j := by
        rintro ⟨j, hj, h⟩; exact absurd (hupd_lt (1, 1) j hj h) (by decide)
      have h11_ne : Function.update (Function.update σ i0 1) i1 1 ≠ singleExcitation1D i0 := by
        intro h; exact absurd (hupd_eq (1, 1) h) (by decide)
      simp only [h00_ne, h01_lt, h01_ne, h10_lt, h11_lt, h11_ne, ↓reduceIte, mul_zero, add_zero]
    rw [hsum2, ampShiftGate_apply_00, ampShiftGate_apply_10]
    by_cases hlt : ∃ j : Fin n, j.val < k ∧ σ = singleExcitation1D j
    · obtain ⟨j, hj, rfl⟩ := hlt
      have hji0 : i0 ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp only [i0] at this; omega
      have hji1 : i1 ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp only [i1] at this; omega
      have hpair : (singleExcitation1D j i0, singleExcitation1D j i1) = (0, 0) := by
        simp [singleExcitation1D, hji0, hji1]
      have hupd : Function.update (Function.update (singleExcitation1D j) i0 0) i1 0 =
          singleExcitation1D j := by
        funext t
        by_cases ht1 : t = i1
        · subst ht1; simp [singleExcitation1D, hji1]
        · by_cases ht0 : t = i0
          · subst ht0; simp [Function.update_of_ne ht1, singleExcitation1D, hji0]
          · simp [Function.update_of_ne ht1, Function.update_of_ne ht0]
      have hex1 : ∃ j' : Fin n, j'.val < k + 1 ∧ singleExcitation1D j = singleExcitation1D j' :=
        ⟨j, by omega, rfl⟩
      have hex0 : ∃ j' : Fin n, j'.val < k ∧
          Function.update (Function.update (singleExcitation1D j) i0 0) i1 0 =
            singleExcitation1D j' := ⟨j, hj, hupd⟩
      rw [ite_eq_left hex0, ite_eq_left hex1, hpair]
      simp
    · by_cases hi0_eq : σ = singleExcitation1D i0
      · subst hi0_eq
        have hpair : (singleExcitation1D i0 i0, singleExcitation1D i0 i1) = (1, 0) := by
          simp [singleExcitation1D, hi01.symm]
        have hupd : Function.update (Function.update (singleExcitation1D i0) i0 1) i1 0 =
            singleExcitation1D i0 := by
          funext t
          by_cases ht1 : t = i1
          · subst ht1; simp [singleExcitation1D, hi01.symm]
          · by_cases ht0 : t = i0
            · subst ht0; simp [Function.update_of_ne ht1, singleExcitation1D]
            · simp [Function.update_of_ne ht1, Function.update_of_ne ht0]
        have hex1 : ∃ j' : Fin n, j'.val < k + 1 ∧
            singleExcitation1D i0 = singleExcitation1D j' := ⟨i0, by simp [i0], rfl⟩
        rw [ite_eq_left hex1]
        simp only [hpair, hupd, ↓reduceIte, Prod.mk.injEq, one_ne_zero_fin2, false_and,
          zero_mul, zero_add]
        rw [← Complex.ofReal_mul]
        exact congrArg Complex.ofReal hmul_cos
      · by_cases hi1_eq : σ = singleExcitation1D i1
        · subst hi1_eq
          have hpair : (singleExcitation1D i1 i0, singleExcitation1D i1 i1) = (0, 1) := by
            simp [singleExcitation1D, hi01]
          have hupd : Function.update (Function.update (singleExcitation1D i1) i0 1) i1 0 =
              singleExcitation1D i0 := by
            funext t
            by_cases ht1 : t = i1
            · subst ht1; simp [singleExcitation1D, hi01.symm]
            · by_cases ht0 : t = i0
              · subst ht0; simp [Function.update_of_ne ht1, singleExcitation1D]
              · simp [singleExcitation1D, ht1, ht0]
          have hnot_lt : ¬∃ j' : Fin n, j'.val < k + 1 ∧
              singleExcitation1D i1 = singleExcitation1D j' := by
            rintro ⟨j', hj', heq⟩
            have h1 := congrFun heq i1
            simp only [singleExcitation1D, ↓reduceIte] at h1
            by_cases h : i1 = j'
            · subst h; dsimp only [i1] at hj'; omega
            · rw [ite_eq_right h] at h1; exact Fin.zero_ne_one h1.symm
          rw [ite_eq_right hnot_lt, ite_eq_left rfl]
          simp only [hpair, hupd, ↓reduceIte, Prod.mk.injEq, Fin.zero_ne_one,
            one_ne_zero_fin2, and_false, and_self, zero_mul, zero_add]
          rw [← Complex.ofReal_mul]
          exact congrArg Complex.ofReal hmul_sin
        · have hnot_lt : ¬∃ j' : Fin n, j'.val < k + 1 ∧ σ = singleExcitation1D j' := by
            rintro ⟨j', hj', rfl⟩
            by_cases h : j'.val < k
            · exact hlt ⟨j', h, rfl⟩
            · have heq : j' = i0 := Fin.ext (by dsimp only [i0]; omega)
              exact hi0_eq (by rw [heq])
          have hterm1 :
              (if (σ i0, σ i1) = (0, 0) then (1 : ℂ) else 0) *
                (if ∃ j : Fin n, j.val < k ∧
                    Function.update (Function.update σ i0 0) i1 0 = singleExcitation1D j then
                  ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) else 0) = 0 := by
            split_ifs with hp hex
            · exfalso
              obtain ⟨j, hj, hupd⟩ := hex
              have hs : σ = singleExcitation1D j := by
                have h0 : σ i0 = 0 := (Prod.mk.inj hp).1
                have h1 : σ i1 = 0 := (Prod.mk.inj hp).2
                rw [← hupd]
                funext t
                by_cases ht1 : t = i1
                · subst ht1; simp [h1]
                · by_cases ht0 : t = i0
                  · subst ht0; simp [Function.update_of_ne ht1, h0]
                  · simp [Function.update_of_ne ht1, Function.update_of_ne ht0]
              exact hlt ⟨j, hj, hs⟩
            · simp
            · simp
            · simp
          have hterm2 :
              (if (σ i0, σ i1) = (1, 0) then ((Real.cos (θ / 2) : ℝ) : ℂ)
                else if (σ i0, σ i1) = (0, 1) then ((Real.sin (θ / 2) : ℝ) : ℂ) else 0) *
                (if Function.update (Function.update σ i0 1) i1 0 = singleExcitation1D i0 then
                  ((Real.sqrt (((n - k : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ) else 0) = 0 := by
            split_ifs with hp1 hupd hp2 hupd'
            · exfalso
              have hs : σ = singleExcitation1D i0 := by
                have h0 : σ i0 = 1 := (Prod.mk.inj hp1).1
                have h1 : σ i1 = 0 := (Prod.mk.inj hp1).2
                rw [← hupd]
                funext t
                by_cases ht1 : t = i1
                · subst ht1; simp [h1]
                · by_cases ht0 : t = i0
                  · subst ht0; simp [Function.update_of_ne ht1, h0]
                  · simp [Function.update_of_ne ht1, Function.update_of_ne ht0]
              exact hi0_eq hs
            · simp
            · exfalso
              have hs : σ = singleExcitation1D i1 := by
                have h0 : σ i0 = 0 := (Prod.mk.inj hp2).1
                have h1 : σ i1 = 1 := (Prod.mk.inj hp2).2
                funext t
                by_cases ht1 : t = i1
                · subst ht1; simp [h1, singleExcitation1D]
                · by_cases ht0 : t = i0
                  · subst ht0; simp [h0, singleExcitation1D, hi01]
                  · have ht := congrFun hupd' t
                    simp [Function.update_of_ne ht1, singleExcitation1D, ht0] at ht
                    simp [singleExcitation1D, ht1, ht]
              exact hi1_eq hs
            · simp
            · simp
            · simp
          rw [hterm1, hterm2, add_zero, ite_eq_right hnot_lt, ite_eq_right hi1_eq]

/-- **Exact W-state quantum circuit theorem (`main.tex`, line 673)**:
starting from `|1, 0, …, 0⟩` and applying the `n - 1` serial two-qubit unitary gates
`G_i = (C_{i+1} X_i)(C_i R_{Y_{i+1}}(θ_i))` with `θ_i = 2 arccos(√(1 / (n - i)))`
(`0 ≤ i ≤ n - 2`) prepares the exact uniform `n`-qubit W-state `|W⟩`. -/
theorem wCircuitState_eq_wState1D (n : ℕ) (hn : 1 ≤ n) (σ : Fin n → Fin 2) :
    wCircuitState n hn σ =
      if ∃ j : Fin n, σ = singleExcitation1D j then ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) else 0 := by
  rw [wCircuitState, wCircuitPrefix_eq hn (n - 1) le_rfl σ]
  have hsub : n - (n - 1) = 1 := by omega
  have hsqrt : Real.sqrt (((n - (n - 1) : ℕ) : ℝ) / (n : ℝ)) = 1 / Real.sqrt (n : ℝ) := by
    rw [hsub, Nat.cast_one, Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [hsqrt]
  by_cases h1 : ∃ j : Fin n, j.val < n - 1 ∧ σ = singleExcitation1D j
  · obtain ⟨j, hj, rfl⟩ := h1
    have hex : ∃ j' : Fin n, singleExcitation1D j = singleExcitation1D j' := ⟨j, rfl⟩
    rw [ite_eq_left ⟨j, hj, rfl⟩, ite_eq_left hex]
  · by_cases h2 : σ = singleExcitation1D ⟨n - 1, by omega⟩
    · subst h2
      have hex : ∃ j' : Fin n, singleExcitation1D ⟨n - 1, by omega⟩ = singleExcitation1D j' :=
        ⟨⟨n - 1, by omega⟩, rfl⟩
      simp [h1, hex]
    · have hnot : ¬∃ j' : Fin n, σ = singleExcitation1D j' := by
        rintro ⟨j', rfl⟩
        by_cases hj : j'.val < n - 1
        · exact h1 ⟨j', hj, rfl⟩
        · have heq : j' = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          exact h2 (by rw [heq])
      simp [h1, h2, hnot]

/-! ### Part 3: Unconditional Non-Degenerate Entangled Joint Non-Vacuity Witness -/

/-- **Unconditional non-degenerate `3 × 3` W-state 2D isoTNS witness**:
verifies joint satisfiability of `IsIsoTNS`, `maxBond ≤ 2`, unit norm, exact support size `9`,
and genuine multi-qubit entanglement (non-product state). -/
theorem nondegenerate_3x3_w_witness :
    ∃ g : PEPS 3 3 2,
      g.IsIsoTNS ∧ g.maxBond ≤ 2 ∧ ‖g.state‖ = 1 ∧
      (Finset.univ.filter fun σ : Fin 3 → Fin 3 → Fin 2 ↦ 0 < g.bornProb σ).card = 9 ∧
      (g.eval (singleExcitationGrid (0, 0)) * g.eval (singleExcitationGrid (2, 2)) ≠
        g.eval (fun _ _ ↦ 0) *
          g.eval (fun i j ↦ if (i, j) = (0, 0) ∨ (i, j) = (2, 2) then 1 else 0)) := by
  refine ⟨wIsoTNS 2 2, wIsoTNS_isIsoTNS 2 2, wIsoTNS_maxBond_le_two 2 2,
    wIsoTNS_norm 2 2, ?_, ?_⟩
  · simpa only [PEPSGrid.bornProb_eq, wIsoTNS_eval] using w_support_card 2 2
  · rw [wIsoTNS_eval, wIsoTNS_eval, wIsoTNS_eval, wIsoTNS_eval]
    have hw1 : gridWeight (singleExcitationGrid ((0 : Fin 3), (0 : Fin 3))) = 1 :=
      (gridWeight_eq_one_iff_exists_singleExcitation _).mpr ⟨(0, 0), rfl⟩
    have hw2 : gridWeight (singleExcitationGrid ((2 : Fin 3), (2 : Fin 3))) = 1 :=
      (gridWeight_eq_one_iff_exists_singleExcitation _).mpr ⟨(2, 2), rfl⟩
    have hw0 : gridWeight (fun (_ : Fin 3) (_ : Fin 3) ↦ (0 : Fin 2)) = 0 := by
      simp [gridWeight, bitWeight]
    have hw0_ne : gridWeight (fun (_ : Fin 3) (_ : Fin 3) ↦ (0 : Fin 2)) ≠ 1 := by
      rw [hw0]; decide
    rw [wAmplitude, wAmplitude, wAmplitude, wAmplitude,
      ite_eq_left hw1, ite_eq_left hw2, ite_eq_right hw0_ne]
    have hne : ((1 / Real.sqrt ((((2 : ℕ) : ℝ) + 1) * (((2 : ℕ) : ℝ) + 1)) : ℝ) : ℂ) ≠ 0 := by
      have hpos : (0 : ℝ) < 1 / Real.sqrt ((((2 : ℕ) : ℝ) + 1) * (((2 : ℕ) : ℝ) + 1)) := by
        positivity
      exact_mod_cast hpos.ne'
    rw [zero_mul]
    exact mul_ne_zero hne hne

end Papers.arxiv_2602_02245

end
