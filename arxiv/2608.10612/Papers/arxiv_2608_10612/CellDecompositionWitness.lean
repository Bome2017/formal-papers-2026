module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Cell Decomposition Assumption 2 Non-Vacuity Witness

Constructive lattice-cube realization of `IsCellDecomposition` (Assumption 2, `\label{assump:R_N}`)
and `constraintManifold` (`(3.1a)`–`(3.1c)`) on a shrinking cubic mesh covering `B(0, N^{1/9})`
for the uniform state `(ρ, u, e) = (1, 0, 3 / 2)` with `K = 0`, `Φ = 0`.

## Main declarations

* `Papers.«arxiv-2608.10612».exists_isCellDecomposition_witness`: non-vacuity witness for
  `IsCellDecomposition`, `constraintManifold`, and vanishing out-of-union particle fraction.

## Source correspondence

* `main.tex` (`arXiv:2608.10612v1`, Section 3, lines 780–820).
-/

public section

noncomputable section

open Bornology Filter Finset MeasureTheory Metric Real Set
open scoped ENNReal InnerProductSpace Nat RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

private def witnessK (N : ℕ) : ℕ := Nat.floor ((N : ℝ) ^ (1 / 9 : ℝ)) + 1
private def witnessM (N : ℕ) : ℕ := 2 * witnessK N ^ 2
private def witnessNu (N : ℕ) : ℕ := witnessM N ^ 3

private lemma witnessK_pos (N : ℕ) : 0 < witnessK N := Nat.succ_pos _

private lemma witnessNu_pos (N : ℕ) : 0 < witnessNu N := by
  unfold witnessNu witnessM; have hk := witnessK_pos N; positivity

private def witnessIdxEquiv (N : ℕ) : (Fin 3 → Fin (witnessM N)) ≃ Fin (witnessNu N) :=
  Fintype.equivFinOfCardEq (by simp [witnessNu])

private def witnessIdx (N : ℕ) (p : Fin (witnessNu N)) : Fin 3 → Fin (witnessM N) :=
  (witnessIdxEquiv N).symm p

private def witnessCube (N : ℕ) (p : Fin (witnessNu N)) : Set Space3 :=
  {x : Space3 | ∀ α : Fin 3,
    x α ∈ Ico (-(witnessK N : ℝ) + ((witnessIdx N p α : ℕ) : ℝ) / (witnessK N : ℝ))
      (-(witnessK N : ℝ) + (((witnessIdx N p α : ℕ) : ℝ) + 1) / (witnessK N : ℝ))}

private def witnessCenter (N : ℕ) (p : Fin (witnessNu N)) : Space3 :=
  WithLp.toLp 2 fun α ↦
    -(witnessK N : ℝ) + ((witnessIdx N p α : ℕ) : ℝ) / (witnessK N : ℝ) +
      1 / (2 * (witnessK N : ℝ))

private def witnessOutPos (N : ℕ) : Space3 :=
  WithLp.toLp 2 ![((witnessK N : ℝ) + 1), 0, 0]

private def witnessC (N : ℕ) : ℕ := 2 * (N / (2 * witnessNu N))

private def witnessMN (N : ℕ) : ℝ :=
  if witnessC N = 0 then 1 else ((1 / (witnessK N : ℝ)) ^ 3) / (witnessC N : ℝ)

private def witnessEps (N : ℕ) : ℝ := (N : ℝ) ^ (-(1 / 3 : ℝ))

private def witnessVel (i : ℕ) : Space3 :=
  if i % 2 = 0 then WithLp.toLp 2 ![Real.sqrt 3, 0, 0]
  else WithLp.toLp 2 ![-Real.sqrt 3, 0, 0]

private def witnessPhase (N : ℕ) : Phase3 N :=
  (fun i : Fin N ↦
    if hi : (i : ℕ) < witnessNu N * witnessC N then
      witnessCenter N ⟨(i : ℕ) / witnessC N,
        (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hi)).mpr hi⟩
    else witnessOutPos N,
   fun i : Fin N ↦ witnessVel (i : ℕ))

private lemma witnessK_tendsto_real : Tendsto (fun N : ℕ ↦ (witnessK N : ℝ)) atTop atTop := by
  have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 9 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 9)).comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono (fun N ↦ ?_) h1
  have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 9 : ℝ))
  have hcast : (witnessK N : ℝ) = (Nat.floor ((N : ℝ) ^ (1 / 9 : ℝ)) : ℝ) + 1 := by simp [witnessK]
  linarith

private lemma witnessK_le_two_rpow {N : ℕ} (hN : 1 ≤ N) :
    (witnessK N : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 9 : ℝ) := by
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hr1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ) := Real.one_le_rpow h1 (by norm_num)
  have hfl : (Nat.floor ((N : ℝ) ^ (1 / 9 : ℝ)) : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ) :=
    Nat.floor_le (by positivity)
  have hcast : (witnessK N : ℝ) = (Nat.floor ((N : ℝ) ^ (1 / 9 : ℝ)) : ℝ) + 1 := by simp [witnessK]
  linarith

private lemma witnessNu_ratio_tendsto :
    Tendsto (fun N : ℕ ↦ (2 * (witnessNu N : ℝ)) / (N : ℝ)) atTop (𝓝 0) := by
  have hlim0 :
      Tendsto (fun N : ℕ ↦ (1024 : ℝ) * ((N : ℝ) ^ (-(1 / 3 : ℝ)))) atTop (𝓝 (1024 * 0)) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      tendsto_natCast_atTop_atTop).const_mul (1024 : ℝ)
  have hlim : Tendsto (fun N : ℕ ↦ (1024 : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ by positivity) (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk := witnessK_le_two_rpow hN
  have hk0 : (0 : ℝ) ≤ (witnessK N : ℝ) := Nat.cast_nonneg _
  have hnu : 2 * (witnessNu N : ℝ) = 16 * (witnessK N : ℝ) ^ 6 := by
    simp [witnessNu, witnessM]; ring
  have hpow6 : (witnessK N : ℝ) ^ 6 ≤ 64 * (N : ℝ) ^ (2 / 3 : ℝ) := by
    calc (witnessK N : ℝ) ^ 6
        ≤ (2 * (N : ℝ) ^ (1 / 9 : ℝ)) ^ 6 := pow_le_pow_left₀ hk0 hk 6
      _ = 64 * ((N : ℝ) ^ (1 / 9 : ℝ)) ^ (6 : ℕ) := by ring
      _ = 64 * (N : ℝ) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 9 : ℝ)) 6, ← Real.rpow_mul (Nat.cast_nonneg N)]
          norm_num
  have hdiv : (N : ℝ) ^ (2 / 3 : ℝ) / (N : ℝ) = (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hNpos]; norm_num
  rw [hnu]
  calc (16 * (witnessK N : ℝ) ^ 6) / (N : ℝ)
      ≤ (16 * (64 * (N : ℝ) ^ (2 / 3 : ℝ))) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hNpos.le
    _ = 1024 * ((N : ℝ) ^ (2 / 3 : ℝ) / (N : ℝ)) := by ring
    _ = 1024 * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [hdiv]

private lemma witnessCube_measurable (N : ℕ) (p : Fin (witnessNu N)) :
    MeasurableSet (witnessCube N p) := by
  have hpre : witnessCube N p =
      (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹'
        (univ.pi fun α ↦
          Ico (-(witnessK N : ℝ) + ((witnessIdx N p α : ℕ) : ℝ) / (witnessK N : ℝ))
            (-(witnessK N : ℝ) + (((witnessIdx N p α : ℕ) : ℝ) + 1) / (witnessK N : ℝ))) := by
    ext x; simp [witnessCube]
  rw [hpre]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    (PiLp.volume_preserving_ofLp (Fin 3)).measurable

private lemma witnessCube_volume_real (N : ℕ) (p : Fin (witnessNu N)) :
    volume.real (witnessCube N p) = 1 / (witnessK N : ℝ) ^ 3 := by
  let a : Fin 3 → ℝ := fun α ↦
    -(witnessK N : ℝ) + ((witnessIdx N p α : ℕ) : ℝ) / (witnessK N : ℝ)
  let b : Fin 3 → ℝ := fun α ↦
    -(witnessK N : ℝ) + (((witnessIdx N p α : ℕ) : ℝ) + 1) / (witnessK N : ℝ)
  have hk : (0 : ℝ) < (witnessK N : ℝ) := Nat.cast_pos.mpr (witnessK_pos N)
  have hsub : ∀ α, b α - a α = 1 / (witnessK N : ℝ) := fun α ↦ by dsimp only [a, b]; ring
  have hle : a ≤ b := fun α ↦ sub_nonneg.mp (by rw [hsub α]; positivity)
  have hpre :
      witnessCube N p = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' (univ.pi fun α ↦ Ico (a α) (b α)) := by
    ext x; simp [witnessCube, a, b]
  rw [measureReal_def, hpre,
    (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet,
    volume_pi_Ico_toReal hle]
  simp_rw [hsub]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

private lemma witnessCube_dist_le (N : ℕ) (p : Fin (witnessNu N))
    {x y : Space3} (hx : x ∈ witnessCube N p) (hy : y ∈ witnessCube N p) :
    dist x y ≤ Real.sqrt 3 / (witnessK N : ℝ) := by
  have hk : (0 : ℝ) < (witnessK N : ℝ) := Nat.cast_pos.mpr (witnessK_pos N)
  have hcoord : ∀ α : Fin 3, dist (x α) (y α) ^ 2 ≤ (1 / (witnessK N : ℝ)) ^ 2 := by
    intro α
    obtain ⟨hx1, hx2⟩ := hx α
    obtain ⟨hy1, hy2⟩ := hy α
    have hdiff : (((witnessIdx N p α : ℕ) : ℝ) + 1) / (witnessK N : ℝ) -
        ((witnessIdx N p α : ℕ) : ℝ) / (witnessK N : ℝ) = 1 / (witnessK N : ℝ) := by ring
    have hdx : |x α - y α| ≤ 1 / (witnessK N : ℝ) :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [Real.dist_eq]
    exact sq_le_sq' (by linarith [abs_nonneg (x α - y α)]) hdx
  have hsq : dist x y ^ 2 ≤ 3 * (1 / (witnessK N : ℝ)) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    calc ∑ α : Fin 3, dist (x α) (y α) ^ 2
        ≤ ∑ _α : Fin 3, (1 / (witnessK N : ℝ)) ^ 2 := Finset.sum_le_sum fun α _ ↦ hcoord α
      _ = 3 * (1 / (witnessK N : ℝ)) ^ 2 := by simp
  rw [← Real.sqrt_sq dist_nonneg]
  refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity), mul_one_div]

private lemma witnessCube_pairwiseDisjoint (N : ℕ) :
    PairwiseDisjoint (univ : Set (Fin (witnessNu N))) (witnessCube N) := by
  intro p _ q _ hpq
  refine Set.disjoint_left.mpr fun x hxp hxq ↦ ?_
  have hidx : witnessIdx N p ≠ witnessIdx N q :=
    fun h ↦ hpq ((witnessIdxEquiv N).symm.injective h)
  obtain ⟨α, hα⟩ := Function.ne_iff.mp hidx
  obtain ⟨hp1, hp2⟩ := hxp α
  obtain ⟨hq1, hq2⟩ := hxq α
  have hk : (0 : ℝ) < (witnessK N : ℝ) := Nat.cast_pos.mpr (witnessK_pos N)
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hα) with hlt | hlt
  · have hle : (((witnessIdx N p α : ℕ) : ℝ) + 1) ≤ ((witnessIdx N q α : ℕ) : ℝ) := by
      exact_mod_cast hlt
    have hdiv : (((witnessIdx N p α : ℕ) : ℝ) + 1) / (witnessK N : ℝ) ≤
        ((witnessIdx N q α : ℕ) : ℝ) / (witnessK N : ℝ) :=
      div_le_div_of_nonneg_right hle hk.le
    linarith
  · have hle : (((witnessIdx N q α : ℕ) : ℝ) + 1) ≤ ((witnessIdx N p α : ℕ) : ℝ) := by
      exact_mod_cast hlt
    have hdiv : (((witnessIdx N q α : ℕ) : ℝ) + 1) / (witnessK N : ℝ) ≤
        ((witnessIdx N p α : ℕ) : ℝ) / (witnessK N : ℝ) :=
      div_le_div_of_nonneg_right hle hk.le
    linarith

private lemma mem_witnessCube_union_of_Ico {N : ℕ} {x : Space3}
    (hx : ∀ α : Fin 3, -(witnessK N : ℝ) ≤ x α ∧ x α < (witnessK N : ℝ)) :
    x ∈ ⋃ p : Fin (witnessNu N), witnessCube N p := by
  have hk : (0 : ℝ) < (witnessK N : ℝ) := Nat.cast_pos.mpr (witnessK_pos N)
  have hm : ∀ α : Fin 3,
      Nat.floor ((x α + (witnessK N : ℝ)) * (witnessK N : ℝ)) < witnessM N := by
    intro α
    have hlt := (hx α).2
    have hnonneg : 0 ≤ (x α + (witnessK N : ℝ)) * (witnessK N : ℝ) :=
      mul_nonneg (by linarith [(hx α).1]) hk.le
    refine (Nat.floor_lt hnonneg).mpr ?_
    have hm_cast : (witnessM N : ℝ) = 2 * (witnessK N : ℝ) ^ 2 := by simp [witnessM]
    rw [hm_cast]; nlinarith
  let f : Fin 3 → Fin (witnessM N) :=
    fun α ↦ ⟨Nat.floor ((x α + (witnessK N : ℝ)) * (witnessK N : ℝ)), hm α⟩
  refine mem_iUnion.mpr ⟨(witnessIdxEquiv N) f, fun α ↦ ?_⟩
  have hid : witnessIdx N ((witnessIdxEquiv N) f) α = f α := by simp [witnessIdx]
  rw [hid]
  have hfl1 : ((f α : ℕ) : ℝ) ≤ (x α + (witnessK N : ℝ)) * (witnessK N : ℝ) :=
    Nat.floor_le (mul_nonneg (by linarith [(hx α).1]) hk.le)
  have hfl2 : (x α + (witnessK N : ℝ)) * (witnessK N : ℝ) < ((f α : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  refine ⟨?_, ?_⟩
  · have := div_le_div_of_nonneg_right hfl1 hk.le
    rw [mul_div_cancel_right₀ _ hk.ne'] at this; linarith
  · have := div_lt_div_of_pos_right hfl2 hk
    rw [mul_div_cancel_right₀ _ hk.ne'] at this; linarith

private lemma witnessOutPos_not_mem (N : ℕ) :
    witnessOutPos N ∉ ⋃ p : Fin (witnessNu N), witnessCube N p := by
  rw [mem_iUnion]; rintro ⟨p, hp⟩
  have h0 := (hp 0).2
  have hk : (0 : ℝ) < (witnessK N : ℝ) := Nat.cast_pos.mpr (witnessK_pos N)
  have hle : ((witnessIdx N p 0 : ℕ) : ℝ) + 1 ≤ (witnessM N : ℝ) := by
    exact_mod_cast (witnessIdx N p 0).isLt
  have hdiv : (((witnessIdx N p 0 : ℕ) : ℝ) + 1) / (witnessK N : ℝ) ≤
      (witnessM N : ℝ) / (witnessK N : ℝ) := div_le_div_of_nonneg_right hle hk.le
  have hm : (witnessM N : ℝ) / (witnessK N : ℝ) = 2 * (witnessK N : ℝ) := by
    simp [witnessM]; field_simp [hk.ne']
  have hcoord : witnessOutPos N 0 = (witnessK N : ℝ) + 1 := by simp [witnessOutPos]
  linarith

private lemma witnessCenter_mem (N : ℕ) (p : Fin (witnessNu N)) :
    witnessCenter N p ∈ witnessCube N p := by
  intro α
  have hk : (0 : ℝ) < (witnessK N : ℝ) := Nat.cast_pos.mpr (witnessK_pos N)
  have hc : witnessCenter N p α =
      -(witnessK N : ℝ) + ((witnessIdx N p α : ℕ) : ℝ) / (witnessK N : ℝ) +
        1 / (2 * (witnessK N : ℝ)) := rfl
  have hright : -(witnessK N : ℝ) + (((witnessIdx N p α : ℕ) : ℝ) + 1) / (witnessK N : ℝ) =
      -(witnessK N : ℝ) + ((witnessIdx N p α : ℕ) : ℝ) / (witnessK N : ℝ) +
        1 / (witnessK N : ℝ) := by ring
  rw [hc, hright]
  refine ⟨?_, ?_⟩
  · have : 0 < 1 / (2 * (witnessK N : ℝ)) := by positivity
    linarith
  · have : 1 / (2 * (witnessK N : ℝ)) < 1 / (witnessK N : ℝ) := by gcongr; linarith
    linarith

private lemma witnessCenter_mem_iff (N : ℕ) (p q : Fin (witnessNu N)) :
    witnessCenter N q ∈ witnessCube N p ↔ q = p := by
  constructor
  · intro hmem; by_contra hne
    exact Set.disjoint_left.mp (witnessCube_pairwiseDisjoint N (mem_univ q) (mem_univ p) hne)
      (witnessCenter_mem N q) hmem
  · rintro rfl; exact witnessCenter_mem N q

private lemma witnessVel_sum_zero (b h : ℕ) :
    ∑ r ∈ Finset.range (2 * h), (witnessVel (b + r) 0 : ℝ) = 0 := by
  induction h with
  | zero => simp
  | succ h ih =>
    have h2 : 2 * (h + 1) = (2 * h + 1) + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, zero_add]
    dsimp only [witnessVel]
    split_ifs with h1 h2 <;> first | omega | simp

private lemma witnessVel_norm_sq (i : ℕ) : ‖witnessVel i‖ ^ 2 = 3 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  by_cases h : i % 2 = 0 <;> simp [witnessVel, h]

private lemma witnessPhase_mem_constraintManifold {N : ℕ} (hN : 2 * witnessNu N ≤ N) :
    witnessPhase N ∈ constraintManifold N (witnessNu N) (witnessMN N) 0 (witnessEps N)
      (fun _ ↦ 0) (witnessCube N) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 3 / 2) := by
  classical
  rw [mem_constraintManifold_iff]
  ext q j
  have hCpos : 0 < witnessC N := by
    have hdiv : 0 < N / (2 * witnessNu N) := Nat.div_pos hN (by have := witnessNu_pos N; omega)
    unfold witnessC; omega
  have hCne : witnessC N ≠ 0 := hCpos.ne'
  have hm_mul : witnessMN N * (witnessC N : ℝ) = 1 / (witnessK N : ℝ) ^ 3 := by
    simp only [witnessMN, hCne, ↓reduceIte]
    have hCr : (witnessC N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hCne
    field_simp [hCr]
  have hmul_le : witnessNu N * witnessC N ≤ N := by
    calc witnessNu N * witnessC N
        = (2 * witnessNu N) * (N / (2 * witnessNu N)) := by simp [witnessC]; ring
      _ ≤ N := Nat.mul_div_le N (2 * witnessNu N)
  let f : Fin (witnessC N) ↪ Fin N :=
    ⟨fun r ↦ ⟨(q : ℕ) * witnessC N + (r : ℕ), by
      have h1 : (q : ℕ) + 1 ≤ witnessNu N := q.isLt
      have h2 : (q : ℕ) * witnessC N + (r : ℕ) < ((q : ℕ) + 1) * witnessC N := by
        have := r.isLt; nlinarith
      have h3 : ((q : ℕ) + 1) * witnessC N ≤ witnessNu N * witnessC N :=
        Nat.mul_le_mul_right _ h1
      omega⟩, fun r1 r2 h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩
  have hfilt :
      (Finset.univ.filter fun i : Fin N ↦ (witnessPhase N).1 i ∈ witnessCube N q) =
        Finset.univ.map f := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
    constructor
    · intro hi_mem
      have hi_lt : (i : ℕ) < witnessNu N * witnessC N := by
        by_contra hnot
        have hpos : (witnessPhase N).1 i = witnessOutPos N := by simp [witnessPhase, hnot]
        rw [hpos] at hi_mem
        exact witnessOutPos_not_mem N (mem_iUnion.mpr ⟨q, hi_mem⟩)
      have hdiv_lt : (i : ℕ) / witnessC N < witnessNu N := (Nat.div_lt_iff_lt_mul hCpos).mpr hi_lt
      let q' : Fin (witnessNu N) := ⟨(i : ℕ) / witnessC N, hdiv_lt⟩
      have hpos : (witnessPhase N).1 i = witnessCenter N q' := by simp [witnessPhase, hi_lt, q']
      rw [hpos, witnessCenter_mem_iff] at hi_mem
      have hq_eq : (i : ℕ) / witnessC N = (q : ℕ) := congrArg Fin.val hi_mem
      refine ⟨⟨(i : ℕ) % witnessC N, Nat.mod_lt _ hCpos⟩, Fin.ext ?_⟩
      change (q : ℕ) * witnessC N + (i : ℕ) % witnessC N = (i : ℕ)
      rw [← hq_eq, mul_comm, Nat.div_add_mod]
    · rintro ⟨r, rfl⟩
      have hi_lt : (q : ℕ) * witnessC N + (r : ℕ) < witnessNu N * witnessC N := by
        have h1 : (q : ℕ) + 1 ≤ witnessNu N := q.isLt
        have h2 : (q : ℕ) * witnessC N + (r : ℕ) < ((q : ℕ) + 1) * witnessC N := by
          have := r.isLt; nlinarith
        have h3 : ((q : ℕ) + 1) * witnessC N ≤ witnessNu N * witnessC N :=
          Nat.mul_le_mul_right _ h1
        omega
      have hdiv : ((q : ℕ) * witnessC N + (r : ℕ)) / witnessC N = (q : ℕ) := by
        rw [mul_comm (q : ℕ) (witnessC N), Nat.mul_add_div hCpos,
          Nat.div_eq_of_lt r.isLt, add_zero]
      have hpos : (witnessPhase N).1 (f r) = witnessCenter N q := by
        dsimp only [witnessPhase, f]
        split_ifs with h
        · congr 1; exact Fin.ext hdiv
        · exact absurd hi_lt h
      rw [hpos]; exact witnessCenter_mem N q
  have hvol_q : volume.real (witnessCube N q) = 1 / (witnessK N : ℝ) ^ 3 :=
    witnessCube_volume_real N q
  fin_cases j
  · change cellMass (witnessMN N) (witnessCube N q) (witnessPhase N) =
      ∫ _x in witnessCube N q, (1 : ℝ)
    rw [cellMass_def, setIntegral_const, smul_eq_mul, mul_one]
    convert (by
      rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin, hm_mul, hvol_q] :
      witnessMN N * ((Finset.univ.filter fun i : Fin N ↦
        (witnessPhase N).1 i ∈ witnessCube N q).card : ℝ) = volume.real (witnessCube N q))
  · change cellMomentum (witnessMN N) (witnessCube N q) 0 (witnessPhase N) =
      ∫ _x in witnessCube N q, (0 : Space3) 0 * (1 : ℝ)
    rw [cellMomentum_def, PiLp.zero_apply, zero_mul, integral_zero]
    convert (by
      rw [hfilt, Finset.sum_map]
      have hfn : ∀ r : Fin (witnessC N),
          (witnessPhase N).2 (f r) 0 = witnessVel ((q : ℕ) * witnessC N + (r : ℕ)) 0 :=
        fun _ ↦ rfl
      simp_rw [hfn]
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ witnessVel ((q : ℕ) * witnessC N + r) 0),
        witnessC, witnessVel_sum_zero, mul_zero] :
      witnessMN N * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦
        (witnessPhase N).1 i ∈ witnessCube N q), (witnessPhase N).2 i 0 = 0)
  · change cellMomentum (witnessMN N) (witnessCube N q) 1 (witnessPhase N) =
      ∫ _x in witnessCube N q, (0 : Space3) 1 * (1 : ℝ)
    rw [cellMomentum_def, PiLp.zero_apply, zero_mul, integral_zero]
    convert (by
      have h0 : ∀ i : Fin N, (witnessPhase N).2 i 1 = 0 := fun i ↦ by
        simp only [witnessPhase, witnessVel]; split_ifs <;> simp
      simp [h0] :
      witnessMN N * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦
        (witnessPhase N).1 i ∈ witnessCube N q), (witnessPhase N).2 i 1 = 0)
  · change cellMomentum (witnessMN N) (witnessCube N q) 2 (witnessPhase N) =
      ∫ _x in witnessCube N q, (0 : Space3) 2 * (1 : ℝ)
    rw [cellMomentum_def, PiLp.zero_apply, zero_mul, integral_zero]
    convert (by
      have h0 : ∀ i : Fin N, (witnessPhase N).2 i 2 = 0 := fun i ↦ by
        simp only [witnessPhase, witnessVel]; split_ifs <;> simp
      simp [h0] :
      witnessMN N * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦
        (witnessPhase N).1 i ∈ witnessCube N q), (witnessPhase N).2 i 2 = 0)
  · change cellEnergy (witnessMN N) 0 (witnessEps N) (fun _ ↦ 0) (witnessCube N q)
        (witnessPhase N) =
      ∫ _x in witnessCube N q, (3 / 2 : ℝ) * (1 : ℝ)
    rw [cellEnergy_def, mul_one, setIntegral_const, smul_eq_mul]
    convert (by
      rw [hfilt, Finset.sum_map]
      have hnorm : ∀ r : Fin (witnessC N), ‖(witnessPhase N).2 (f r)‖ ^ 2 +
          0 * ∑ k ∈ Finset.univ.erase (f r), (0 : ℝ) = 3 := fun r ↦ by
        simp only [zero_mul, add_zero, witnessPhase]; exact witnessVel_norm_sq _
      simp_rw [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hvol_q, ← hm_mul]; ring :
      (witnessMN N / 2) * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦
        (witnessPhase N).1 i ∈ witnessCube N q),
          (‖(witnessPhase N).2 i‖ ^ 2 + 0 * ∑ k ∈ Finset.univ.erase i, (0 : ℝ)) =
        volume.real (witnessCube N q) * (3 / 2 : ℝ))

/-- Genuine non-vacuity witness for `IsCellDecomposition`, `constraintManifold`, and vanishing
out-of-union particle fraction on the uniform state `(ρ, u, e) = (1, 0, 3/2)` with `K = 0`. -/
theorem exists_isCellDecomposition_witness :
    ∃ (ν : ℕ → ℕ) (R : (N : ℕ) → Fin (ν N) → Set Space3) (mN ε : ℕ → ℝ) (P : ∀ N, Phase3 N),
      (∀ᶠ N in atTop, 0 < mN N ∧ 0 < ε N) ∧
      IsCellDecomposition ν R mN ε 0 (fun _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ 0)
        (fun _ _ ↦ 3 / 2) ∧
      (∀ᶠ N in atTop,
        P N ∈ constraintManifold N (ν N) (mN N) 0 (ε N) (fun _ ↦ 0) (R N)
          (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 3 / 2)) ∧
      Tendsto (fun N : ℕ ↦
        ((@Finset.filter (Fin N) (fun i : Fin N ↦ (P N).1 i ∉ ⋃ p : Fin (ν N), R N p)
          (Classical.decPred _) Finset.univ).card : ℝ) / (N : ℝ))
        atTop (𝓝 0) := by
  classical
  refine ⟨witnessNu, witnessCube, witnessMN, witnessEps, witnessPhase, ?_, ?_, ?_, ?_⟩
  · refine eventually_atTop.mpr ⟨1, fun N hN ↦ ⟨?_, ?_⟩⟩
    · have hk : (0 : ℝ) < (witnessK N : ℝ) := Nat.cast_pos.mpr (witnessK_pos N)
      by_cases hC : witnessC N = 0
      · simp [witnessMN, hC]
      · have hCpos : (0 : ℝ) < (witnessC N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC)
        simp only [witnessMN, hC, ↓reduceIte]; positivity
    · exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  · have hNu_tendsto : Tendsto witnessNu atTop atTop := by
      refine tendsto_atTop_mono (fun N ↦ ?_) (tendsto_natCast_atTop_iff.mp witnessK_tendsto_real)
      have hk := witnessK_pos N
      have h1 : witnessK N ≤ witnessM N := by unfold witnessM; nlinarith
      exact h1.trans (by unfold witnessNu; exact Nat.le_self_pow (by decide) _)
    have hdiam_tendsto :
        Tendsto (fun N ↦ ⨆ p : Fin (witnessNu N), Metric.diam (witnessCube N p)) atTop (𝓝 0) := by
      have hlim0 : Tendsto (fun N ↦ Real.sqrt 3 * (witnessK N : ℝ)⁻¹) atTop (𝓝 (Real.sqrt 3 * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp witnessK_tendsto_real)
      have hlim : Tendsto (fun N ↦ Real.sqrt 3 / (witnessK N : ℝ)) atTop (𝓝 0) := by
        simpa only [← div_eq_mul_inv, mul_zero] using hlim0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ ↦ Real.iSup_nonneg fun _ ↦ Metric.diam_nonneg) fun N ↦ ?_
      have : Nonempty (Fin (witnessNu N)) := ⟨⟨0, witnessNu_pos N⟩⟩
      refine ciSup_le fun p ↦ Metric.diam_le_of_forall_dist_le (by positivity)
        fun x hx y hy ↦ witnessCube_dist_le N p hx hy
    have heps_tendsto :
        Tendsto (fun N ↦
          ⨆ p : Fin (witnessNu N), (witnessEps N) ^ 3 / volume.real (witnessCube N p))
          atTop (𝓝 0) := by
      have hlim0 :
          Tendsto (fun N : ℕ ↦ (8 : ℝ) * ((N : ℝ) ^ (-(2 / 3 : ℝ)))) atTop (𝓝 (8 * 0)) :=
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
          tendsto_natCast_atTop_atTop).const_mul (8 : ℝ)
      have hlim : Tendsto (fun N : ℕ ↦ (8 : ℝ) * (N : ℝ) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using hlim0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ ↦ Real.iSup_nonneg fun _ ↦
          div_nonneg (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) 3) measureReal_nonneg)
        (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
      have : Nonempty (Fin (witnessNu N)) := ⟨⟨0, witnessNu_pos N⟩⟩
      refine ciSup_le fun p ↦ ?_
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have heps3 : (witnessEps N) ^ 3 = (N : ℝ)⁻¹ := by
        rw [witnessEps, ← Real.rpow_natCast ((N : ℝ) ^ (-(1 / 3 : ℝ))) 3,
          ← Real.rpow_mul hNpos.le]
        norm_num; exact Real.rpow_neg_one (N : ℝ)
      have hrew : (N : ℝ)⁻¹ / (1 / (witnessK N : ℝ) ^ 3) = (witnessK N : ℝ) ^ 3 / (N : ℝ) := by
        rw [one_div, div_inv_eq_mul, mul_comm, ← div_eq_mul_inv]
      rw [heps3, witnessCube_volume_real N p, hrew]
      have hk := witnessK_le_two_rpow hN
      have hk0 : (0 : ℝ) ≤ (witnessK N : ℝ) := Nat.cast_nonneg _
      have hpow3 : (witnessK N : ℝ) ^ 3 ≤ 8 * (N : ℝ) ^ (1 / 3 : ℝ) := by
        calc (witnessK N : ℝ) ^ 3
            ≤ (2 * (N : ℝ) ^ (1 / 9 : ℝ)) ^ 3 := pow_le_pow_left₀ hk0 hk 3
          _ = 8 * ((N : ℝ) ^ (1 / 9 : ℝ)) ^ (3 : ℕ) := by ring
          _ = 8 * (N : ℝ) ^ (1 / 3 : ℝ) := by
              rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 9 : ℝ)) 3, ← Real.rpow_mul hNpos.le]
              norm_num
      have hdiv : (N : ℝ) ^ (1 / 3 : ℝ) / (N : ℝ) = (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hNpos]; norm_num
      calc (witnessK N : ℝ) ^ 3 / (N : ℝ)
          ≤ (8 * (N : ℝ) ^ (1 / 3 : ℝ)) / (N : ℝ) := div_le_div_of_nonneg_right hpow3 hNpos.le
        _ = 8 * ((N : ℝ) ^ (1 / 3 : ℝ) / (N : ℝ)) := by ring
        _ = 8 * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by rw [hdiv]
    refine ⟨Eventually.of_forall fun N ↦ ⟨witnessCube_pairwiseDisjoint N, fun p ↦ ⟨?_, ?_, ?_⟩⟩,
      hNu_tendsto, ?_, hdiam_tendsto, heps_tendsto, ?_⟩
    · exact witnessCube_measurable N p
    · exact Metric.isBounded_iff.mpr ⟨Real.sqrt 3 / (witnessK N : ℝ), fun x hx y hy ↦
        witnessCube_dist_le N p hx hy⟩
    · rw [witnessCube_volume_real N p]
      have : (0 : ℝ) < (witnessK N : ℝ) := Nat.cast_pos.mpr (witnessK_pos N)
      positivity
    · intro rad
      refine (Filter.tendsto_atTop.mp witnessK_tendsto_real rad).mono fun N hrad x hx ↦
        mem_witnessCube_union_of_Ico fun α ↦ ?_
      have hxnorm : ‖x‖ < rad := mem_ball_zero_iff.mp hx
      have hcoord : |x α| ≤ ‖x‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x α
      have hlt : |x α| < (witnessK N : ℝ) := lt_of_lt_of_le (lt_of_le_of_lt hcoord hxnorm) hrad
      exact ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2⟩
    · intro x₀ t r P _ hr hP _
      have hev : ∀ᶠ N in atTop,
          cellMass (witnessMN N) (r N) (P N) = volume.real (r N) ∧
          (∀ α : Fin 3, cellMomentum (witnessMN N) (r N) α (P N) = 0) ∧
          cellEnergy (witnessMN N) 0 (witnessEps N) (fun _ ↦ 0) (r N) (P N) =
            (3 / 2 : ℝ) * volume.real (r N) ∧
          0 < volume.real (r N) := by
        refine (hr.and hP).mono fun N ⟨⟨p, hrp, _⟩, hPN⟩ ↦ ?_
        rw [mem_constraintManifold_iff] at hPN
        have h0 := congrArg (fun f ↦ f p 0) hPN
        have h1 := congrArg (fun f ↦ f p 1) hPN
        have h2 := congrArg (fun f ↦ f p 2) hPN
        have h3 := congrArg (fun f ↦ f p 3) hPN
        have h4 := congrArg (fun f ↦ f p 4) hPN
        change cellMass (witnessMN N) (witnessCube N p) (P N) =
          ∫ _x in witnessCube N p, (1 : ℝ) at h0
        change cellMomentum (witnessMN N) (witnessCube N p) 0 (P N) =
          ∫ _x in witnessCube N p, (0 : Space3) 0 * (1 : ℝ) at h1
        change cellMomentum (witnessMN N) (witnessCube N p) 1 (P N) =
          ∫ _x in witnessCube N p, (0 : Space3) 1 * (1 : ℝ) at h2
        change cellMomentum (witnessMN N) (witnessCube N p) 2 (P N) =
          ∫ _x in witnessCube N p, (0 : Space3) 2 * (1 : ℝ) at h3
        change cellEnergy (witnessMN N) 0 (witnessEps N) (fun _ ↦ 0) (witnessCube N p) (P N) =
          ∫ _x in witnessCube N p, (3 / 2 : ℝ) * (1 : ℝ) at h4
        rw [setIntegral_const, smul_eq_mul, mul_one] at h0
        simp only [PiLp.zero_apply, zero_mul, integral_zero] at h1 h2 h3
        rw [mul_one, setIntegral_const, smul_eq_mul] at h4
        rw [hrp]
        refine ⟨h0, fun α ↦ ?_, by linarith, ?_⟩
        · fin_cases α <;> [exact h1; exact h2; exact h3]
        · rw [witnessCube_volume_real N p]
          have : (0 : ℝ) < (witnessK N : ℝ) := Nat.cast_pos.mpr (witnessK_pos N)
          positivity
      refine ⟨?_, fun α ↦ ?_, ?_⟩
      · refine tendsto_const_nhds.congr' (hev.mono fun N ⟨hm, _, _, hvol⟩ ↦ ?_)
        dsimp only; rw [hm, div_self hvol.ne']
      · refine tendsto_const_nhds.congr' (hev.mono fun N ⟨_, hmom, _, _⟩ ↦ ?_)
        dsimp only; rw [hmom α, zero_div]; simp
      · refine tendsto_const_nhds.congr' (hev.mono fun N ⟨hm, _, hene, hvol⟩ ↦ ?_)
        dsimp only; rw [hm, hene, mul_div_cancel_right₀ _ hvol.ne']
  · have hlt : ∀ᶠ N in atTop, (2 * (witnessNu N : ℝ)) / (N : ℝ) < 1 :=
      witnessNu_ratio_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    refine (hlt.and (eventually_ge_atTop 1)).mono fun N ⟨hdiv, hN1⟩ ↦ ?_
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle_real : 2 * (witnessNu N : ℝ) ≤ (N : ℝ) := (div_lt_one hNpos).mp hdiv |>.le
    exact witnessPhase_mem_constraintManifold (by exact_mod_cast hle_real)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds witnessNu_ratio_tendsto
      (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (eventually_atTop.mpr ⟨1, fun N hN1 ↦ ?_⟩)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub : (Finset.univ.filter fun i : Fin N ↦
        (witnessPhase N).1 i ∉ ⋃ p : Fin (witnessNu N), witnessCube N p) ⊆
        Finset.univ.filter fun i : Fin N ↦ witnessNu N * witnessC N ≤ (i : ℕ) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hnot
      push Not at hnot
      have hpos : (witnessPhase N).1 i = witnessCenter N ⟨(i : ℕ) / witnessC N,
          (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hnot)).mpr hnot⟩ := by
        simp [witnessPhase, hnot]
      apply hi.2; rw [hpos]; exact mem_iUnion.mpr ⟨_, witnessCenter_mem N _⟩
    have hcard : (Finset.univ.filter fun i : Fin N ↦
        witnessNu N * witnessC N ≤ (i : ℕ)).card ≤ 2 * witnessNu N := by
      have hle : (Finset.univ.filter fun i : Fin N ↦
          witnessNu N * witnessC N ≤ (i : ℕ)).card ≤ (Finset.range (2 * witnessNu N)).card := by
        refine Finset.card_le_card_of_injOn (fun i : Fin N ↦ (i : ℕ) - witnessNu N * witnessC N)
          (fun i hi ↦ ?_) (fun i hi j hj hij ↦ ?_)
        · rw [Finset.mem_coe, Finset.mem_filter] at hi
          rw [Finset.mem_coe, Finset.mem_range]
          have hrem : N = witnessNu N * witnessC N + N % (2 * witnessNu N) := by
            have : witnessNu N * witnessC N = (2 * witnessNu N) * (N / (2 * witnessNu N)) := by
              simp [witnessC]; ring
            rw [this, Nat.div_add_mod]
          have hmod : N % (2 * witnessNu N) < 2 * witnessNu N :=
            Nat.mod_lt N (by have := witnessNu_pos N; omega)
          dsimp only; have := i.isLt; omega
        · rw [Finset.mem_coe, Finset.mem_filter] at hi hj
          dsimp only at hij; exact Fin.ext (by omega)
      simpa only [Finset.card_range] using hle
    have hcard_le : ((Finset.univ.filter fun i : Fin N ↦
        (witnessPhase N).1 i ∉ ⋃ p : Fin (witnessNu N), witnessCube N p).card : ℝ) ≤
        2 * (witnessNu N : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans hcard
    rw [@Finset.filter_congr_decidable _ _ _ (Classical.decPred _)]
    exact div_le_div_of_nonneg_right hcard_le hNpos.le

end Papers.arxiv_2608_10612
