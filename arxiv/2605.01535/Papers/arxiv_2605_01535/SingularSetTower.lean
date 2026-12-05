module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Hencl, Yi Ru-Ya Zhang, "Bounded
   continuous weak quasiregular mappings that fail to be quasiregular", arXiv:2605.01535 (v1),
   https://arxiv.org/abs/2605.01535, DOI: https://doi.org/10.1090/proc/17827. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01535.SingularSetBlowup

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Cantor-Branching Exact Ball-Packing Towers

This module constructs the inductive Cantor-branching exact ball-packing tower
(`exists_cantor_packing_tower`) used in the proof of the singular-set Hausdorff dimension theorem
(`\label{dimension}`, lines 469–553) of Stanislav Hencl and Yi Ru-Ya Zhang, *Bounded Continuous
weak quasiregular mappings that fail to be quasiregular* (`arXiv:2605.01535`,
`arXiv:2605.01535`
`Bounded_weak_quasiregular_mappings_that_fail_to_be_quasiregular.tex`).

## Main declarations

* `Papers.«arxiv-2605.01535».exists_cantor_packing_tower`.

## Source correspondence

* `arXiv:2605.01535`:
  * Lines 469–525 (`\label{dimension}`): `exists_cantor_packing_tower`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set Sobolev TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace MeasureTheory NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2605_01535

section CantorPackingTower

private structure CantorTowerStage (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (M k : ℕ) (δ_k : ℝ) where
  U : Set E
  c : ℕ → E
  r : ℕ → ℝ
  z : (Fin k → Fin M) → E
  idx : (Fin k → Fin M) → ℕ
  isOpen_U : IsOpen U
  packing : MeasureTheory.IsExactBallPacking U c r
  r_le : ∀ j, r j ≤ δ_k
  idx_c : ∀ w, c (idx w) = z w
  idx_r : ∀ w, r (idx w) = δ_k
  cb_sub : ∀ w, Metric.closedBall (z w) δ_k ⊆ U
  cb_disj : Pairwise (Function.onFun Disjoint fun w ↦ Metric.closedBall (z w) δ_k)

private structure CantorTowerPrefix (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (a α c_T δ : ℝ) (δ_seq : ℕ → ℝ) (M k : ℕ) where
  U : ℕ → Set E
  c : ℕ → ℕ → E
  r : ℕ → ℕ → ℝ
  z : ∀ m : ℕ, (Fin m → Fin M) → E
  idx : ∀ m : ℕ, (Fin m → Fin M) → ℕ
  isOpen_U : ∀ m ≤ k, IsOpen (U m)
  packing : ∀ m ≤ k, MeasureTheory.IsExactBallPacking (U m) (c m) (r m)
  r_le : ∀ m ≤ k, ∀ j, r m j ≤ δ_seq m
  uSucc : ∀ m < k, U (m + 1) = ⋃ j, Metric.ball (c m j) (a * r m j)
  idx_c : ∀ m ≤ k, ∀ w, c m (idx m w) = z m w
  idx_r : ∀ m ≤ k, ∀ w, r m (idx m w) = δ_seq m
  cb_sub : ∀ m ≤ k, ∀ w, Metric.closedBall (z m w) (δ_seq m) ⊆ U m
  cb_disj : ∀ m ≤ k, Pairwise (Function.onFun Disjoint fun w ↦ Metric.closedBall (z m w) (δ_seq m))
  child_sub : ∀ (m : ℕ), m < k → ∀ (w : Fin m → Fin M) (i : Fin M),
    Metric.closedBall (z (m + 1) (Fin.snoc w i)) (δ_seq (m + 1)) ⊆
      Metric.closedBall (z m w) (δ_seq m)
  child_sep : ∀ (m : ℕ), m < k → ∀ (w : Fin m → Fin M),
    Pairwise (fun i j : Fin M ↦
      3 * δ_seq (m + 1) ≤ dist (z (m + 1) (Fin.snoc w i)) (z (m + 1) (Fin.snoc w j)))
  center_lb : ∀ (m : ℕ), m < k → ∀ (w : Fin (m + 1) → Fin M),
    c_T * (1 + δ) ^ m ≤ ‖iteratedApprox c r a α (m + 1) (z (m + 1) w)‖

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- One inductive step of the Cantor-branching exact ball-packing tower. -/
private lemma cantor_tower_step (hn : 3 ≤ finrank ℝ E)
    {a r₀ δ lam c_T α : ℝ} (ha : 0 < a) (ha1 : a < 1) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    (hα : 1 < α) (hlam_eq : lam = (1 + δ) * a ^ α)
    (hcT_eq : c_T = r₀ * a ^ (1 - α) / (12 * Real.sqrt (finrank ℝ E : ℝ)))
    {M : ℕ} (hM_ge1 : 1 ≤ M)
    (hM_lb : ∀ k : ℕ,
      (M : ℝ) ≤ ((a * (r₀ * lam ^ k) /
        (6 * Real.sqrt (finrank ℝ E : ℝ) * (r₀ * lam ^ (k + 1)))) ^ finrank ℝ E) / 2)
    (hgrid : ∀ k : ℕ,
      24 * Real.sqrt (finrank ℝ E : ℝ) * (r₀ * lam ^ (k + 1)) ≤ a * (r₀ * lam ^ k))
    (k : ℕ) (st : CantorTowerStage E M k (r₀ * lam ^ k))
    (F_k : E → E)
    (hF_aff : ∀ j, ∀ x ∈ ball (st.c j) (a * st.r j),
      F_k x = F_k (st.c j) + (a ^ (-((k + 1 : ℕ) : ℝ) * α)) • (x - st.c j)) :
    ∃ (st1 : CantorTowerStage E M (k + 1) (r₀ * lam ^ (k + 1))),
      st1.U = ⋃ j, ball (st.c j) (a * st.r j) ∧
      (∀ (w : Fin k → Fin M) (i : Fin M),
        closedBall (st1.z (Fin.snoc w i)) (r₀ * lam ^ (k + 1)) ⊆
          closedBall (st.z w) (r₀ * lam ^ k)) ∧
      (∀ (w : Fin k → Fin M),
        Pairwise (fun i j : Fin M ↦
          3 * (r₀ * lam ^ (k + 1)) ≤
            dist (st1.z (Fin.snoc w i)) (st1.z (Fin.snoc w j)))) ∧
      (∀ (w : Fin k → Fin M) (i : Fin M),
        c_T * (1 + δ) ^ k ≤ ‖F_k (st1.z (Fin.snoc w i))‖) := by
  have hdim_pos : 0 < finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdim_pos
  have hsqrt_pos : 0 < Real.sqrt (finrank ℝ E : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hdim_pos)
  have hlam0 : 0 < lam := by rw [hlam_eq]; positivity
  let δ_seq : ℕ → ℝ := fun m ↦ r₀ * lam ^ m
  have hδ_seq_pos : ∀ m, 0 < δ_seq m := fun m ↦ by dsimp [δ_seq]; positivity
  have hδ_seq_nonneg : ∀ m, 0 ≤ δ_seq m := fun m ↦ (hδ_seq_pos m).le
  let Uk1 : Set E := ⋃ j, ball (st.c j) (a * st.r j)
  have hUk1_open : IsOpen Uk1 := isOpen_iUnion fun _ ↦ isOpen_ball
  let t_par : ℝ := a ^ (-((k + 1 : ℕ) : ℝ) * α)
  have ht_par : 0 < t_par := Real.rpow_pos_of_pos ha _
  have hchild_each : ∀ w : Fin k → Fin M,
      ∃ z_ch : Fin M → E,
        (∀ i, closedBall (z_ch i) (δ_seq (k + 1)) ⊆ ball (st.z w) (a * δ_seq k)) ∧
        Pairwise (fun i j ↦ 3 * δ_seq (k + 1) ≤ dist (z_ch i) (z_ch j)) ∧
        Pairwise (Function.onFun Disjoint fun i ↦ closedBall (z_ch i) (δ_seq (k + 1))) ∧
        (∀ i, c_T * (1 + δ) ^ k ≤
          ‖F_k (st.z w) + t_par • (z_ch i - st.z w)‖) := by
    intro w
    obtain ⟨M_ch, z_ch0, hM_ch_lb, hcb_ch, hsep_ch, hdisj_ch, hT_ch⟩ :=
      exists_good_cantor_children hn (st.z w) (F_k (st.z w)) (hδ_seq_pos (k + 1)) ht_par
        (hgrid k)
    have hM_le_ch : M ≤ M_ch := by
      have h1 : (M : ℝ) ≤ (M_ch : ℝ) := (hM_lb k).trans hM_ch_lb
      exact_mod_cast h1
    let emb : Fin M ↪ Fin M_ch := Fin.castLEEmb hM_le_ch
    refine ⟨fun i ↦ z_ch0 (emb i), fun i ↦ hcb_ch (emb i),
      fun i j hij ↦ hsep_ch (emb.injective.ne hij),
      fun i j hij ↦ hdisj_ch (emb.injective.ne hij), fun i ↦ ?_⟩
    have hT_eq : t_par * (a * δ_seq k) / (12 * Real.sqrt (finrank ℝ E : ℝ)) =
        c_T * (1 + δ) ^ k := by
      dsimp [t_par, δ_seq]
      rw [hlam_eq, hcT_eq]
      have hnum : a ^ (-((k + 1 : ℕ) : ℝ) * α) * (a * (r₀ * ((1 + δ) * a ^ α) ^ k)) =
          (r₀ * a ^ (1 - α)) * (1 + δ) ^ k := by
        rw [mul_pow, ← Real.rpow_natCast (a ^ α) k, ← Real.rpow_mul ha.le]
        have hexp_ne : 1 + -((k + 1 : ℕ) : ℝ) * α ≠ 0 := by push_cast; nlinarith
        calc a ^ (-((k + 1 : ℕ) : ℝ) * α) * (a * (r₀ * ((1 + δ) ^ k * a ^ (α * (k : ℝ)))))
            = r₀ * (a * a ^ (-((k + 1 : ℕ) : ℝ) * α) * a ^ (α * (k : ℝ))) * (1 + δ) ^ k := by
              ring
          _ = r₀ * a ^ (1 + -((k + 1 : ℕ) : ℝ) * α + α * (k : ℝ)) * (1 + δ) ^ k := by
              rw [← Real.rpow_one_add' ha.le hexp_ne, ← Real.rpow_add ha]
          _ = (r₀ * a ^ (1 - α)) * (1 + δ) ^ k := by
              have heq_e : 1 + -((k + 1 : ℕ) : ℝ) * α + α * (k : ℝ) = 1 - α := by
                push_cast; ring
              rw [heq_e]
      rw [hnum]
      ring
    rw [← hT_eq]
    exact hT_ch (emb i)
  let z_ch : (Fin k → Fin M) → Fin M → E := fun w ↦ Classical.choose (hchild_each w)
  have hch_ball : ∀ w i, closedBall (z_ch w i) (δ_seq (k + 1)) ⊆ ball (st.z w) (a * δ_seq k) :=
    fun w ↦ (Classical.choose_spec (hchild_each w)).1
  have hch_sep : ∀ w, Pairwise (fun i j : Fin M ↦
      3 * δ_seq (k + 1) ≤ dist (z_ch w i) (z_ch w j)) :=
    fun w ↦ (Classical.choose_spec (hchild_each w)).2.1
  have hch_disj : ∀ w, Pairwise (Function.onFun Disjoint fun i ↦
      closedBall (z_ch w i) (δ_seq (k + 1))) :=
    fun w ↦ (Classical.choose_spec (hchild_each w)).2.2.1
  have hch_lb : ∀ w i, c_T * (1 + δ) ^ k ≤
      ‖F_k (st.z w) + t_par • (z_ch w i - st.z w)‖ :=
    fun w ↦ (Classical.choose_spec (hchild_each w)).2.2.2
  let zk1 : (Fin (k + 1) → Fin M) → E := fun w' ↦
    z_ch (Fin.init w') (w' (Fin.last k))
  have hzk1_snoc : ∀ (w : Fin k → Fin M) (i : Fin M), zk1 (Fin.snoc w i) = z_ch w i := by
    intro w i; dsimp [zk1]; rw [Fin.init_snoc, Fin.snoc_last]
  let eW : (Fin (k + 1) → Fin M) ≃ Fin (M ^ (k + 1)) :=
    (Fintype.equivFinOfCardEq (by simp))
  have hzk1_sub_Uk1 : ∀ w', closedBall (zk1 w') (δ_seq (k + 1)) ⊆ Uk1 := by
    intro w'
    have h1 : closedBall (zk1 w') (δ_seq (k + 1)) ⊆
        ball (st.z (Fin.init w')) (a * δ_seq k) := hch_ball _ _
    refine h1.trans (fun x hx ↦ mem_iUnion.2 ⟨st.idx (Fin.init w'), ?_⟩)
    rwa [st.idx_c, st.idx_r]
  have hzk1_disj : Pairwise (Function.onFun Disjoint fun w' : Fin (k + 1) → Fin M ↦
      closedBall (zk1 w') (δ_seq (k + 1))) := by
    intro w₁ w₂ hne
    by_cases hinit : Fin.init w₁ = Fin.init w₂
    · have hlast : w₁ (Fin.last k) ≠ w₂ (Fin.last k) := by
        intro heq
        apply hne
        rw [← Fin.snoc_init_self w₁, ← Fin.snoc_init_self w₂, hinit, heq]
      dsimp [Function.onFun, zk1]
      rw [hinit]
      exact hch_disj (Fin.init w₂) hlast
    · refine (st.cb_disj hinit).mono ?_ ?_
      · exact (hch_ball (Fin.init w₁) (w₁ (Fin.last k))).trans
          (ball_subset_closedBall.trans
            (closedBall_subset_closedBall (by nlinarith [hδ_seq_pos k])))
      · exact (hch_ball (Fin.init w₂) (w₂ (Fin.last k))).trans
          (ball_subset_closedBall.trans
            (closedBall_subset_closedBall (by nlinarith [hδ_seq_pos k])))
  have hrem1 : (Uk1 \ ⋃ m : Fin (M ^ (k + 1)),
      closedBall (zk1 (eW.symm m)) (δ_seq (k + 1))).Nonempty := by
    let w₀ : Fin k → Fin M := fun _ ↦ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hM_ge1⟩
    let B_par : Set E := ball (st.z w₀) (a * δ_seq k)
    let U_ch : Set E := ⋃ i : Fin M, closedBall (z_ch w₀ i) (δ_seq (k + 1))
    have hB_par_ne : (B_par \ U_ch).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp
      have hsub_ch : B_par ⊆ U_ch := Set.sdiff_eq_empty.1 hemp
      have hmeas_le : volume B_par ≤ volume U_ch := measure_mono hsub_ch
      have hmeas_U : volume U_ch =
          ∑ i : Fin M, volume (closedBall (z_ch w₀ i) (δ_seq (k + 1))) :=
        (measure_iUnion (fun i j hij ↦ hch_disj w₀ hij)
          (fun _ ↦ isClosed_closedBall.measurableSet)).trans (tsum_fintype _)
      have hcb_vol : ∀ i : Fin M, volume (closedBall (z_ch w₀ i) (δ_seq (k + 1))) =
          ENNReal.ofReal ((δ_seq (k + 1)) ^ finrank ℝ E) * volume (ball (0 : E) 1) := fun i ↦ by
        rw [Measure.addHaar_closedBall volume (z_ch w₀ i) (hδ_seq_pos (k + 1)).le,
          Measure.addHaar_ball volume (0 : E) zero_le_one]
      have hB_vol : volume B_par =
          ENNReal.ofReal ((a * δ_seq k) ^ finrank ℝ E) * volume (ball (0 : E) 1) := by
        dsimp [B_par]
        rw [Measure.addHaar_ball volume (st.z w₀) (mul_nonneg ha.le (hδ_seq_pos k).le),
          Measure.addHaar_ball volume (0 : E) zero_le_one]
      rw [hmeas_U, hB_vol] at hmeas_le
      have hmeas_le' : ENNReal.ofReal ((a * δ_seq k) ^ finrank ℝ E) * volume (ball (0 : E) 1) ≤
          ((M : ℝ≥0∞) * ENNReal.ofReal ((δ_seq (k + 1)) ^ finrank ℝ E)) *
            volume (ball (0 : E) 1) := by
        simpa [hcb_vol, δ_seq, mul_assoc, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] using hmeas_le
      have hb0 : volume (ball (0 : E) 1) ≠ 0 :=
        (measure_ball_pos volume (0 : E) zero_lt_one).ne'
      have hbtop : volume (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
      have hle_enn : ENNReal.ofReal ((a * δ_seq k) ^ finrank ℝ E) ≤
          (M : ℝ≥0∞) * ENNReal.ofReal ((δ_seq (k + 1)) ^ finrank ℝ E) :=
        (ENNReal.mul_le_mul_iff_left hb0 hbtop).1 hmeas_le'
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle_enn
      have hM_ub : (M : ℝ) * (δ_seq (k + 1)) ^ finrank ℝ E ≤
          ((a * δ_seq k / (6 * Real.sqrt (finrank ℝ E : ℝ))) ^ finrank ℝ E) / 2 := by
        calc (M : ℝ) * (δ_seq (k + 1)) ^ finrank ℝ E
            ≤ (((a * δ_seq k / (6 * Real.sqrt (finrank ℝ E : ℝ) * δ_seq (k + 1))) ^
                finrank ℝ E) / 2) * (δ_seq (k + 1)) ^ finrank ℝ E :=
              mul_le_mul_of_nonneg_right (hM_lb k) (by positivity)
          _ = ((a * δ_seq k / (6 * Real.sqrt (finrank ℝ E : ℝ))) ^ finrank ℝ E) / 2 := by
              rw [div_pow, div_pow, mul_pow]
              field_simp [(hδ_seq_pos (k + 1)).ne']
              rw [mul_pow]
              ring
      have hstrict : ((a * δ_seq k / (6 * Real.sqrt (finrank ℝ E : ℝ))) ^ finrank ℝ E) / 2 <
          (a * δ_seq k) ^ finrank ℝ E := by
        have h6 : (1 : ℝ) ≤ 6 * Real.sqrt (finrank ℝ E : ℝ) := by
          have hs1 : (1 : ℝ) ≤ Real.sqrt (finrank ℝ E : ℝ) := by
            rw [← Real.sqrt_one]
            exact Real.sqrt_le_sqrt (by exact_mod_cast hdim_pos)
          linarith
        have hdiv_le : a * δ_seq k / (6 * Real.sqrt (finrank ℝ E : ℝ)) ≤ a * δ_seq k :=
          div_le_self (by positivity) h6
        have hpow_le : (a * δ_seq k / (6 * Real.sqrt (finrank ℝ E : ℝ))) ^ finrank ℝ E ≤
            (a * δ_seq k) ^ finrank ℝ E :=
          pow_le_pow_left₀ (by positivity) hdiv_le _
        have hpow_pos : 0 < (a * δ_seq k) ^ finrank ℝ E := by positivity
        linarith
      linarith
    obtain ⟨x_rem, hx_B_par, hx_not_U_ch⟩ := hB_par_ne
    refine ⟨x_rem, ?_, ?_⟩
    · refine mem_iUnion.2 ⟨st.idx w₀, ?_⟩
      rw [st.idx_c, st.idx_r]
      exact hx_B_par
    · simp only [mem_iUnion, not_exists]
      intro m hm
      let w' := eW.symm m
      have hm_par : x_rem ∈ ball (st.z (Fin.init w')) (a * δ_seq k) := hch_ball _ _ hm
      have hpar_eq : Fin.init w' = w₀ := by
        by_contra hne_w
        have hx_w₀ : x_rem ∈ closedBall (st.z w₀) (δ_seq k) :=
          ball_subset_closedBall (ball_subset_ball (by nlinarith [hδ_seq_pos k]) hx_B_par)
        have hx_w' : x_rem ∈ closedBall (st.z (Fin.init w')) (δ_seq k) :=
          ball_subset_closedBall (ball_subset_ball (by nlinarith [hδ_seq_pos k]) hm_par)
        exact disjoint_left.mp (st.cb_disj hne_w) hx_w' hx_w₀
      apply hx_not_U_ch
      refine mem_iUnion.2 ⟨w' (Fin.last k), ?_⟩
      have hzk1_eq : zk1 w' = z_ch w₀ (w' (Fin.last k)) := by
        dsimp [zk1]; rw [hpar_eq]
      rwa [← hzk1_eq]
  let hex1_pack := MeasureTheory.exists_isExactBallPacking_extending hUk1_open (hδ_seq_pos (k + 1))
    (fun m : Fin (M ^ (k + 1)) ↦ zk1 (eW.symm m))
    (fun _ : Fin (M ^ (k + 1)) ↦ δ_seq (k + 1))
    (fun _ ↦ hδ_seq_pos (k + 1)) (fun _ ↦ le_rfl)
    (fun m ↦ hzk1_sub_Uk1 (eW.symm m))
    (fun m₁ m₂ hm ↦ hzk1_disj (eW.symm.injective.ne hm)) hrem1
  let ck1 : ℕ → E := Classical.choose hex1_pack
  let rk1 : ℕ → ℝ := Classical.choose (Classical.choose_spec hex1_pack)
  have hspec1_pack := Classical.choose_spec (Classical.choose_spec hex1_pack)
  let idxk1 : (Fin (k + 1) → Fin M) → ℕ := fun w' ↦ (eW w').1
  have hidx1_c : ∀ w', ck1 (idxk1 w') = zk1 w' := fun w' ↦ by
    have h1 := (hspec1_pack.1 (eW w')).1
    simpa [idxk1] using h1
  have hidx1_r : ∀ w', rk1 (idxk1 w') = δ_seq (k + 1) := fun w' ↦ by
    have h1 := (hspec1_pack.1 (eW w')).2
    simpa [idxk1] using h1
  let st1 : CantorTowerStage E M (k + 1) (δ_seq (k + 1)) :=
    { U := Uk1
      c := ck1
      r := rk1
      z := zk1
      idx := idxk1
      isOpen_U := hUk1_open
      packing := hspec1_pack.2.1
      r_le := hspec1_pack.2.2.1
      idx_c := hidx1_c
      idx_r := hidx1_r
      cb_sub := hzk1_sub_Uk1
      cb_disj := hzk1_disj }
  refine ⟨st1, rfl, ?_, ?_, ?_⟩
  · intro w i
    dsimp [st1]
    rw [hzk1_snoc]
    exact (hch_ball w i).trans
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by nlinarith [hδ_seq_pos k])))
  · intro w i j hij; dsimp [st1]; rw [hzk1_snoc, hzk1_snoc]; exact hch_sep w hij
  · intro w i
    dsimp [st1]
    rw [hzk1_snoc]
    have hz_in : z_ch w i ∈ ball (st.c (st.idx w)) (a * st.r (st.idx w)) := by
      rw [st.idx_c w, st.idx_r w]
      exact hch_ball w i (mem_closedBall_self (hδ_seq_nonneg (k + 1)))
    have haff_z : F_k (z_ch w i) = F_k (st.z w) + t_par • (z_ch w i - st.z w) := by
      have h1 := hF_aff (st.idx w) (z_ch w i) hz_in
      rwa [st.idx_c w] at h1
    rw [haff_z]
    exact hch_lb w i

/-- **Cantor-branching exact ball-packing tower with expanding affine centers**: for `3 ≤ n`,
nonempty open `Ω ⊆ E`, `1 < α`, `1 < p` with `p * α < n`, and `s_target < n * (α - 1) / α`,
there exist a scaling ratio `a ∈ (0, 1/8]`, initial radius `r₀ > 0`, geometric shrinkage
`lam = (9 / 8) * a ^ α ∈ (0, 1)`, branching degree `M ≥ 2`, exact ball packings `(U, c, r)`
exhausting `Ω`, and an embedded separated `M`-ary ball Cantor tree `(z_tree, idx)` inside `Ω`
satisfying the center growth, `W^{1, p}` summability, and Hausdorff dimension critical bounds. -/
theorem exists_cantor_packing_tower (hn : 3 ≤ finrank ℝ E)
    {Ω : Opens E} (hΩne : (Ω : Set E).Nonempty)
    {α p s_target : ℝ} (hα : 1 < α) (hp1 : 1 < p)
    (hs_target : s_target < (finrank ℝ E : ℝ) * (α - 1) / α) :
    ∃ (a r₀ lam : ℝ) (M : ℕ) (U : ℕ → Set E) (c : ℕ → ℕ → E) (r : ℕ → ℕ → ℝ)
      (z_tree : ∀ k : ℕ, (Fin k → Fin M) → E) (idx : ∀ k : ℕ, (Fin k → Fin M) → ℕ),
      0 < a ∧ a ≤ 1 / 8 ∧ a < 1 ∧ 0 < r₀ ∧ 0 < lam ∧ lam < 1 ∧ lam = (9 / 8) * a ^ α ∧
      2 ≤ M ∧
      U 0 = (Ω : Set E) ∧
      (∀ k, U (k + 1) = ⋃ j, ball (c k j) (a * r k j)) ∧
      (∀ k, IsExactBallPacking (U k) (c k) (r k)) ∧
      (∀ k j, r k j ≤ r₀ * lam ^ k) ∧
      (∀ (k : ℕ) (w : Fin k → Fin M), c k (idx k w) = z_tree k w) ∧
      (∀ (k : ℕ) (w : Fin k → Fin M), r k (idx k w) = r₀ * lam ^ k) ∧
      IsSeparatedBallCantorTree z_tree (fun k ↦ r₀ * lam ^ k) ∧
      cantorBallSet z_tree (fun k ↦ r₀ * lam ^ k) ⊆ (Ω : Set E) ∧
      (∀ (k : ℕ) (w : Fin (k + 1) → Fin M),
        (r₀ * a ^ (1 - α) / (12 * Real.sqrt (finrank ℝ E : ℝ))) * (9 / 8 : ℝ) ^ k ≤
          ‖iteratedApprox c r a α (k + 1) (z_tree (k + 1) w)‖) ∧
      0 < (1 - a ^ finrank ℝ E) * (r₀ * a ^ (1 - α) / (12 * Real.sqrt (finrank ℝ E : ℝ))) -
        a ^ (finrank ℝ E + 1 - α) * r₀ * (9 / 8 : ℝ) ∧
      Summable (fun k : ℕ ↦
        a ^ (-((k + 1 : ℕ) : ℝ) * α) * (r₀ * lam ^ k) * (a ^ (k * finrank ℝ E)) ^ (1 / p)) ∧
      ENNReal.ofReal s_target ≤ ENNReal.ofReal (max s_target 0) ∧
      1 ≤ (M : ℝ) * lam ^ (max s_target 0) := by
  have hdim_pos : 0 < finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdim_pos
  have hn_real : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα_sub_pos : 0 < α - 1 := sub_pos.2 hα
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hsqrt_pos : 0 < Real.sqrt (finrank ℝ E : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hdim_pos)
  obtain ⟨x₀, hx₀⟩ := hΩne
  obtain ⟨R_init, hR_init_pos, hR_init_sub⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
  let r₀ : ℝ := R_init / 4
  have hr₀ : 0 < r₀ := div_pos hR_init_pos zero_lt_four
  have hΩ₀_cl_sub : closedBall x₀ (2 * r₀) ⊆ (Ω : Set E) :=
    (closedBall_subset_ball (by dsimp [r₀]; linarith)).trans hR_init_sub
  let s : ℝ := max s_target 0
  have hs_nn : 0 ≤ s := le_max_right _ _
  have hs_lt : s < (finrank ℝ E : ℝ) * (α - 1) / α :=
    max_lt hs_target (by positivity)
  have hγ_pos : 0 < (finrank ℝ E : ℝ) * (α - 1) - α * s := by
    have h1 := (lt_div_iff₀ hα_pos).1 hs_lt
    linarith [mul_comm s α]
  let δ : ℝ := 1 / 8
  have hδ : 0 < δ := by norm_num
  have h1δ : 1 + δ = 9 / 8 := by dsimp [δ]; norm_num
  let C_geom : ℝ := (1 / (12 * Real.sqrt (finrank ℝ E : ℝ) * (1 + δ))) ^ finrank ℝ E *
    (1 + δ) ^ s
  have hC_geom_pos : 0 < C_geom := by dsimp [C_geom]; positivity
  let a : ℝ := min (1 / 8)
    (min ((1 / (2 * (1 + δ))) ^ (p / (finrank ℝ E : ℝ)))
      (min ((1 / (24 * Real.sqrt (finrank ℝ E : ℝ) * (1 + δ))) ^ (1 / (α - 1)))
        (min ((1 / (24 * Real.sqrt (finrank ℝ E : ℝ) * (1 + δ))) ^ (1 / (finrank ℝ E : ℝ)))
          (C_geom ^ (1 / ((finrank ℝ E : ℝ) * (α - 1) - α * s))))))
  have ha : 0 < a := by
    dsimp [a]
    exact lt_min (by norm_num) (lt_min (Real.rpow_pos_of_pos (by positivity) _)
      (lt_min (Real.rpow_pos_of_pos (by positivity) _)
        (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hC_geom_pos _))))
  have ha_le_eighth : a ≤ 1 / 8 := min_le_left _ _
  have ha1 : a < 1 := lt_of_le_of_lt ha_le_eighth (by norm_num)
  let lam : ℝ := (1 + δ) * a ^ α
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam < 1 := by
    have ha_pow_le : a ^ α ≤ a := Real.rpow_le_self_of_le_one ha.le ha1.le hα.le
    dsimp [lam]; rw [h1δ]; linarith
  let δ_seq : ℕ → ℝ := fun k ↦ r₀ * lam ^ k
  have hδ_seq_pos : ∀ k, 0 < δ_seq k := fun k ↦ by dsimp [δ_seq]; positivity
  have hδ_seq_nonneg : ∀ k, 0 ≤ δ_seq k := fun k ↦ (hδ_seq_pos k).le
  have hδ_seq_anti : Antitone δ_seq := antitone_nat_of_succ_le fun k ↦ by
    dsimp [δ_seq]; rw [pow_succ]; nlinarith [mul_pos hr₀ (pow_pos hlam0 k)]
  -- Condition 1: `(1 + δ) * a ^ (n / p) ≤ 1 / 2` for `W^{1,p}` series summability.
  have hcond_Lp : (1 + δ) * a ^ ((finrank ℝ E : ℝ) / p) ≤ 1 / 2 := by
    have ha_le1 : a ≤ (1 / (2 * (1 + δ))) ^ (p / (finrank ℝ E : ℝ)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hrp := Real.rpow_le_rpow ha.le ha_le1 (by positivity : 0 ≤ (finrank ℝ E : ℝ) / p)
    have hdim_ne : (finrank ℝ E : ℝ) ≠ 0 := by positivity
    rw [← Real.rpow_mul (by positivity), div_mul_div_cancel₀ hdim_ne,
      div_self hp_pos.ne', Real.rpow_one] at hrp
    rw [← le_div_iff₀' (by positivity), div_div]
    exact hrp
  -- Condition 2: `24 * √n * (1 + δ) * a ^ (α - 1) ≤ 1`, so `6 * √n * δ_{k+1} ≤ a * δ_k`.
  have hcond_pack : 24 * Real.sqrt (finrank ℝ E : ℝ) * (1 + δ) * a ^ (α - 1) ≤ 1 := by
    have ha_le2 : a ≤ (1 / (24 * Real.sqrt (finrank ℝ E : ℝ) * (1 + δ))) ^ (1 / (α - 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hrp := Real.rpow_le_rpow ha.le ha_le2 (by positivity : 0 ≤ α - 1)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_sub_pos.ne', Real.rpow_one] at hrp
    calc 24 * Real.sqrt (finrank ℝ E : ℝ) * (1 + δ) * a ^ (α - 1)
        ≤ 24 * Real.sqrt (finrank ℝ E : ℝ) * (1 + δ) *
            (1 / (24 * Real.sqrt (finrank ℝ E : ℝ) * (1 + δ))) :=
          mul_le_mul_of_nonneg_left hrp (by positivity)
      _ = 1 := by field_simp
  have hgrid_cond : ∀ k : ℕ, 24 * Real.sqrt (finrank ℝ E : ℝ) * δ_seq (k + 1) ≤ a * δ_seq k := by
    intro k
    have hsplit : δ_seq (k + 1) = δ_seq k * ((1 + δ) * a ^ α) := by
      dsimp [δ_seq, lam]; rw [pow_succ]; ring
    rw [hsplit]
    have ha_split : a ^ α = a * a ^ (α - 1) := by
      conv_lhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add ha, Real.rpow_one]
    rw [ha_split]
    calc 24 * Real.sqrt (finrank ℝ E : ℝ) * (δ_seq k * ((1 + δ) * (a * a ^ (α - 1))))
        = (24 * Real.sqrt (finrank ℝ E : ℝ) * (1 + δ) * a ^ (α - 1)) * (a * δ_seq k) := by ring
      _ ≤ 1 * (a * δ_seq k) := mul_le_mul_of_nonneg_right hcond_pack (by positivity)
      _ = a * δ_seq k := one_mul _
  -- Condition 3: branching count `M` and dimension lower bound `1 ≤ M * lam ^ s`.
  let base_grid : ℝ := a / (6 * Real.sqrt (finrank ℝ E : ℝ) * lam)
  have hbase_ge4 : 4 ≤ base_grid := by
    have ha_split : a ^ α = a * a ^ (α - 1) := by
      conv_lhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add ha, Real.rpow_one]
    have hbase_eq : base_grid = 1 / (6 * Real.sqrt (finrank ℝ E : ℝ) * (1 + δ) * a ^ (α - 1)) := by
      dsimp [base_grid, lam]; rw [ha_split]; field_simp [ha.ne']
    rw [hbase_eq, le_div_iff₀ (by positivity)]
    linarith
  let M : ℕ := Nat.floor ((base_grid ^ finrank ℝ E) / 2)
  have hM_ge32 : 32 ≤ M := by
    refine Nat.le_floor ?_
    have hpow : (4 : ℝ) ^ 3 ≤ base_grid ^ finrank ℝ E :=
      (pow_le_pow_right₀ (by norm_num) hn).trans (pow_le_pow_left₀ (by norm_num) hbase_ge4 _)
    linarith [show (4 : ℝ) ^ 3 = 64 by norm_num]
  have hM_ge2 : 2 ≤ M := by omega
  have hM_ge1 : 1 ≤ M := by omega
  have hM_lb_grid : ∀ k : ℕ,
      (M : ℝ) ≤ ((a * δ_seq k / (6 * Real.sqrt (finrank ℝ E : ℝ) * δ_seq (k + 1))) ^
        finrank ℝ E) / 2 := by
    intro k
    have hratio_eq : a * δ_seq k / (6 * Real.sqrt (finrank ℝ E : ℝ) * δ_seq (k + 1)) =
        base_grid := by
      dsimp [δ_seq, base_grid]; rw [pow_succ]; field_simp [hr₀.ne', hlam0.ne']
    rw [hratio_eq]
    exact Nat.floor_le (by positivity)
  have hdim_crit : 1 ≤ (M : ℝ) * lam ^ s := by
    have ha_le3 : a ≤ C_geom ^ (1 / ((finrank ℝ E : ℝ) * (α - 1) - α * s)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
    have hrp := Real.rpow_le_rpow ha.le ha_le3 hγ_pos.le
    rw [← Real.rpow_mul hC_geom_pos.le, one_div_mul_cancel hγ_pos.ne', Real.rpow_one] at hrp
    have hM_ge_quarter : (base_grid ^ finrank ℝ E) / 4 ≤ (M : ℝ) := by
      have hlt : (base_grid ^ finrank ℝ E) / 2 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
      have h32 : (32 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge32
      linarith
    have hquarter_ge : (1 / (12 * Real.sqrt (finrank ℝ E : ℝ) * (1 + δ))) ^ finrank ℝ E *
        a ^ (-((finrank ℝ E : ℝ) * (α - 1))) ≤ (base_grid ^ finrank ℝ E) / 4 := by
      have ha_split : a ^ α = a * a ^ (α - 1) := by
        conv_lhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add ha, Real.rpow_one]
      have hbase_eq : base_grid = 2 * (1 / (12 * Real.sqrt (finrank ℝ E : ℝ) * (1 + δ))) *
          a ^ (-(α - 1)) := by
        dsimp [base_grid, lam]
        rw [ha_split, Real.rpow_neg ha.le]
        field_simp [ha.ne', hsqrt_pos.ne']; ring
      rw [hbase_eq, mul_pow, mul_pow,
        ← Real.rpow_natCast (a ^ (-(α - 1))) (finrank ℝ E), ← Real.rpow_mul ha.le,
        show -(α - 1) * (finrank ℝ E : ℝ) = -((finrank ℝ E : ℝ) * (α - 1)) by ring]
      have h2n : (4 : ℝ) ≤ (2 : ℝ) ^ finrank ℝ E := by
        have h3 : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ finrank ℝ E := pow_le_pow_right₀ (by norm_num) hn
        linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
      have hpos_rest : 0 ≤ (1 / (12 * Real.sqrt (finrank ℝ E : ℝ) * (1 + δ))) ^ finrank ℝ E *
          a ^ (-((finrank ℝ E : ℝ) * (α - 1))) := by positivity
      calc (1 / (12 * Real.sqrt (finrank ℝ E : ℝ) * (1 + δ))) ^ finrank ℝ E *
              a ^ (-((finrank ℝ E : ℝ) * (α - 1)))
          = 4 * ((1 / (12 * Real.sqrt (finrank ℝ E : ℝ) * (1 + δ))) ^ finrank ℝ E *
              a ^ (-((finrank ℝ E : ℝ) * (α - 1)))) / 4 := by ring
        _ ≤ (2 : ℝ) ^ finrank ℝ E *
              ((1 / (12 * Real.sqrt (finrank ℝ E : ℝ) * (1 + δ))) ^ finrank ℝ E *
                a ^ (-((finrank ℝ E : ℝ) * (α - 1)))) / 4 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2n hpos_rest) zero_le_four
        _ = (2 : ℝ) ^ finrank ℝ E *
              (1 / (12 * Real.sqrt (finrank ℝ E : ℝ) * (1 + δ))) ^ finrank ℝ E *
              a ^ (-((finrank ℝ E : ℝ) * (α - 1))) / 4 := by ring
    have hlam_s : lam ^ s = (1 + δ) ^ s * a ^ (α * s) := by
      dsimp [lam]
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ha.le _), ← Real.rpow_mul ha.le,
        mul_comm α s]
    calc (1 : ℝ) = C_geom * C_geom⁻¹ := (mul_inv_cancel₀ hC_geom_pos.ne').symm
      _ ≤ C_geom * a ^ (-((finrank ℝ E : ℝ) * (α - 1) - α * s)) := by
          rw [Real.rpow_neg ha.le]
          refine mul_le_mul_of_nonneg_left ?_ hC_geom_pos.le
          exact inv_anti₀ (Real.rpow_pos_of_pos ha _) hrp
      _ = ((1 / (12 * Real.sqrt (finrank ℝ E : ℝ) * (1 + δ))) ^ finrank ℝ E *
            a ^ (-((finrank ℝ E : ℝ) * (α - 1)))) * ((1 + δ) ^ s * a ^ (α * s)) := by
          dsimp [C_geom]
          have ha_merge : a ^ (-((finrank ℝ E : ℝ) * (α - 1))) * a ^ (α * s) =
              a ^ (-((finrank ℝ E : ℝ) * (α - 1) - α * s)) := by
            rw [← Real.rpow_add ha]; congr 1; ring
          calc ((1 / (12 * Real.sqrt (finrank ℝ E : ℝ) * (1 + δ))) ^ finrank ℝ E * (1 + δ) ^ s) *
                  a ^ (-((finrank ℝ E : ℝ) * (α - 1) - α * s))
              = (1 / (12 * Real.sqrt (finrank ℝ E : ℝ) * (1 + δ))) ^ finrank ℝ E * (1 + δ) ^ s *
                  (a ^ (-((finrank ℝ E : ℝ) * (α - 1))) * a ^ (α * s)) := by rw [ha_merge]
            _ = ((1 / (12 * Real.sqrt (finrank ℝ E : ℝ) * (1 + δ))) ^ finrank ℝ E *
                  a ^ (-((finrank ℝ E : ℝ) * (α - 1)))) * ((1 + δ) ^ s * a ^ (α * s)) := by ring
      _ ≤ (M : ℝ) * lam ^ s :=
          mul_le_mul (hquarter_ge.trans hM_ge_quarter) hlam_s.ge (by positivity)
            (Nat.cast_nonneg M)
  -- Inductive construction of the exact ball-packing tower and embedded Cantor tree.
  let c_T : ℝ := r₀ * a ^ (1 - α) / (12 * Real.sqrt (finrank ℝ E : ℝ))
  have hcT_pos : 0 < c_T := by dsimp [c_T]; positivity
  have hcoeff_pos :
      0 < (1 - a ^ finrank ℝ E) * c_T - a ^ (finrank ℝ E + 1 - α) * r₀ * (1 + δ) := by
    have ha_le4 : a ≤ (1 / (24 * Real.sqrt (finrank ℝ E : ℝ) * (1 + δ))) ^
        (1 / (finrank ℝ E : ℝ)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    have hrp4 := Real.rpow_le_rpow ha.le ha_le4 (Nat.cast_nonneg (finrank ℝ E))
    have hdim_ne : (finrank ℝ E : ℝ) ≠ 0 := by positivity
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdim_ne, Real.rpow_one,
      Real.rpow_natCast] at hrp4
    have ha_pow_lt : a ^ finrank ℝ E < 1 / 2 := by
      calc a ^ finrank ℝ E ≤ (1 / 8 : ℝ) ^ finrank ℝ E := pow_le_pow_left₀ ha.le ha_le_eighth _
        _ ≤ (1 / 8 : ℝ) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
        _ < 1 / 2 := by norm_num
    have h1 : (1 / 2 : ℝ) * c_T < (1 - a ^ finrank ℝ E) * c_T :=
      mul_lt_mul_of_pos_right (by linarith) hcT_pos
    have h2 : a ^ ((finrank ℝ E : ℝ) + 1 - α) * r₀ * (1 + δ) ≤ (1 / 2 : ℝ) * c_T := by
      have ha_split : a ^ ((finrank ℝ E : ℝ) + 1 - α) = a ^ (1 - α) * a ^ finrank ℝ E := by
        rw [← Real.rpow_natCast a (finrank ℝ E), ← Real.rpow_add ha]
        congr 1; ring
      rw [ha_split]
      have hsub_le : (1 + δ) * a ^ finrank ℝ E ≤ 1 / (24 * Real.sqrt (finrank ℝ E : ℝ)) := by
        calc (1 + δ) * a ^ finrank ℝ E
            ≤ (1 + δ) * (1 / (24 * Real.sqrt (finrank ℝ E : ℝ) * (1 + δ))) :=
              mul_le_mul_of_nonneg_left hrp4 (by positivity)
          _ = 1 / (24 * Real.sqrt (finrank ℝ E : ℝ)) := by field_simp
      calc a ^ (1 - α) * a ^ finrank ℝ E * r₀ * (1 + δ)
          = (r₀ * a ^ (1 - α)) * ((1 + δ) * a ^ finrank ℝ E) := by ring
        _ ≤ (r₀ * a ^ (1 - α)) * (1 / (24 * Real.sqrt (finrank ℝ E : ℝ))) :=
            mul_le_mul_of_nonneg_left hsub_le (by positivity)
        _ = (1 / 2 : ℝ) * c_T := by dsimp [c_T]; field_simp [hsqrt_pos.ne']; ring
    norm_num at h2 ⊢
    linarith
  have hcb0_sub : closedBall x₀ (δ_seq 0) ⊆ (Ω : Set E) := by
    refine Subset.trans ?_ hΩ₀_cl_sub
    dsimp [δ_seq]; rw [pow_zero, mul_one]
    exact closedBall_subset_closedBall (by linarith)
  have hrem0 : ((Ω : Set E) \ ⋃ _ : Fin 1, closedBall x₀ (δ_seq 0)).Nonempty := by
    obtain ⟨e₀, he₀⟩ := exists_norm_eq E zero_le_one
    refine ⟨x₀ + ((3 / 2 : ℝ) * r₀) • e₀, hΩ₀_cl_sub ?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, he₀, mul_one,
        Real.norm_of_nonneg (by positivity)]
      linarith
    · simp only [mem_iUnion, not_exists, mem_closedBall, dist_eq_norm, add_sub_cancel_left,
        norm_smul, he₀, mul_one, not_le]
      intro _
      dsimp [δ_seq]; rw [pow_zero, mul_one, abs_of_pos (by positivity)]; linarith
  let hex0 := MeasureTheory.exists_isExactBallPacking_extending Ω.isOpen (hδ_seq_pos 0)
    (fun _ : Fin 1 ↦ x₀) (fun _ : Fin 1 ↦ δ_seq 0)
    (fun _ ↦ hδ_seq_pos 0) (fun _ ↦ le_rfl) (fun _ ↦ hcb0_sub)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) hrem0
  let c₀ : ℕ → E := Classical.choose hex0
  let r₀_seq : ℕ → ℝ := Classical.choose (Classical.choose_spec hex0)
  have hspec0 := Classical.choose_spec (Classical.choose_spec hex0)
  let step0 : CantorTowerStage E M 0 (δ_seq 0) :=
    { U := (Ω : Set E)
      c := c₀
      r := r₀_seq
      z := fun _ ↦ x₀
      idx := fun _ ↦ 0
      isOpen_U := Ω.isOpen
      packing := hspec0.2.1
      r_le := hspec0.2.2.1
      idx_c := fun _ ↦ (hspec0.1 ⟨0, Nat.zero_lt_one⟩).1
      idx_r := fun _ ↦ (hspec0.1 ⟨0, Nat.zero_lt_one⟩).2
      cb_sub := fun _ ↦ hcb0_sub
      cb_disj := fun w₁ w₂ hne ↦ absurd (funext fun i ↦ Fin.elim0 i) hne }
  -- Inductive tower construction up to level `k`.
  have happrox_congr : ∀ {c₁ c₂ : ℕ → ℕ → E} {r₁ r₂ : ℕ → ℕ → ℝ} (k : ℕ),
      (∀ m < k, Pairwise (Function.onFun Disjoint fun j ↦ ball (c₁ m j) (r₁ m j))) →
      (∀ m < k, c₁ m = c₂ m ∧ r₁ m = r₂ m) →
      iteratedApprox c₁ r₁ a α k = iteratedApprox c₂ r₂ a α k := by
    intro c₁ c₂ r₁ r₂ k
    induction k with
    | zero => intro _ _; ext x; simp [iteratedApprox_zero]
    | succ m ih =>
      intro hdisj hlt
      have h_prev : iteratedApprox c₁ r₁ a α m = iteratedApprox c₂ r₂ a α m :=
        ih (fun j hj ↦ hdisj j (Nat.lt_succ_of_lt hj))
          (fun j hj ↦ hlt j (Nat.lt_succ_of_lt hj))
      obtain ⟨hcm, hrm⟩ := hlt m (Nat.lt_succ_self m)
      have hdisj1 := hdisj m (Nat.lt_succ_self m)
      have hdisj2 : Pairwise (Function.onFun Disjoint fun j ↦ ball (c₂ m j) (r₂ m j)) := by
        simpa [hcm, hrm] using hdisj1
      ext x
      by_cases hx : x ∈ ⋃ j, ball (c₁ m j) (r₁ m j)
      · rcases mem_iUnion.1 hx with ⟨j, hxj⟩
        have hxj2 : x ∈ ball (c₂ m j) (r₂ m j) := by simpa [hcm, hrm] using hxj
        rw [iteratedApprox_succ_of_mem_ball hdisj1 a α hxj,
          iteratedApprox_succ_of_mem_ball hdisj2 a α hxj2, hcm, hrm, h_prev]
      · have hx2 : x ∉ ⋃ j, ball (c₂ m j) (r₂ m j) := by simpa [hcm, hrm] using hx
        rw [iteratedApprox_succ_of_not_mem_iUnion c₁ r₁ a α m hx,
          iteratedApprox_succ_of_not_mem_iUnion c₂ r₂ a α m hx2, h_prev]
  let tower0 : CantorTowerPrefix E a α c_T δ δ_seq M 0 :=
    { U := fun _ ↦ (Ω : Set E)
      c := fun _ ↦ step0.c
      r := fun _ ↦ step0.r
      z := fun _ _ ↦ x₀
      idx := fun _ _ ↦ 0
      isOpen_U := fun _ _ ↦ Ω.isOpen
      packing := fun _ _ ↦ step0.packing
      r_le := fun m hm ↦ by cases Nat.le_zero.1 hm; exact step0.r_le
      uSucc := fun _ hm ↦ absurd hm (Nat.not_lt_zero _)
      idx_c := fun m hm ↦ by
        cases Nat.le_zero.1 hm
        dsimp [step0]
        exact fun _ ↦ (hspec0.1 ⟨0, Nat.zero_lt_one⟩).1
      idx_r := fun m hm ↦ by
        cases Nat.le_zero.1 hm
        dsimp [step0]
        exact fun _ ↦ (hspec0.1 ⟨0, Nat.zero_lt_one⟩).2
      cb_sub := fun m hm ↦ by
        cases Nat.le_zero.1 hm
        exact fun _ ↦ hcb0_sub
      cb_disj := fun m hm ↦ by
        cases Nat.le_zero.1 hm
        exact fun w₁ w₂ hne ↦ absurd (funext fun i ↦ Fin.elim0 i) hne
      child_sub := fun _ hm ↦ absurd hm (Nat.not_lt_zero _)
      child_sep := fun _ hm ↦ absurd hm (Nat.not_lt_zero _)
      center_lb := fun _ hm ↦ absurd hm (Nat.not_lt_zero _) }
  let towerStep : ∀ (k : ℕ), CantorTowerPrefix E a α c_T δ δ_seq M k →
      CantorTowerPrefix E a α c_T δ δ_seq M (k + 1) := fun k ih ↦ by
    let st_k : CantorTowerStage E M k (δ_seq k) :=
      { U := ih.U k
        c := ih.c k
        r := ih.r k
        z := ih.z k
        idx := ih.idx k
        isOpen_U := ih.isOpen_U k le_rfl
        packing := ih.packing k le_rfl
        r_le := ih.r_le k le_rfl
        idx_c := ih.idx_c k le_rfl
        idx_r := ih.idx_r k le_rfl
        cb_sub := ih.cb_sub k le_rfl
        cb_disj := ih.cb_disj k le_rfl }
    let F_k : E → E := iteratedApprox ih.c ih.r a α (k + 1)
    let U_ext : ℕ → Set E := fun m ↦ if hm : m ≤ k then ih.U m else ih.U k
    let c_ext : ℕ → ℕ → E := fun m ↦ if hm : m ≤ k then ih.c m else ih.c k
    let r_ext : ℕ → ℕ → ℝ := fun m ↦ if hm : m ≤ k then ih.r m else ih.r k
    have hpack_ext : ∀ m, IsExactBallPacking (U_ext m) (c_ext m) (r_ext m) := fun m ↦ by
      dsimp [U_ext, c_ext, r_ext]
      split_ifs with hm
      · exact ih.packing m hm
      · exact ih.packing k le_rfl
    have hFk_eq_ext : F_k = iteratedApprox c_ext r_ext a α (k + 1) := by
      refine happrox_congr (k + 1)
        (fun j hj ↦ (ih.packing j (Nat.lt_succ_iff.1 hj)).pairwise_disjoint)
        (fun j hj ↦ ?_)
      have hjk : j ≤ k := Nat.lt_succ_iff.1 hj
      simp [c_ext, r_ext, hjk]
    have hFk_aff : ∀ j, ∀ x ∈ ball (st_k.c j) (a * st_k.r j),
        F_k x = F_k (st_k.c j) + (a ^ (-((k + 1 : ℕ) : ℝ) * α)) • (x - st_k.c j) := by
      intro j x hx
      have hx' : x ∈ ball (c_ext k j) (a * r_ext k j) := by
        simpa [st_k, c_ext, r_ext] using hx
      have h0' : c_ext k j ∈ ball (c_ext k j) (a * r_ext k j) :=
        mem_ball_self (mul_pos ha ((hpack_ext k).radius_pos j))
      have haff_x := iteratedApprox_eq_affine_on_inner_ball ha ha1 hpack_ext α k j hx'
      have haff_c := iteratedApprox_eq_affine_on_inner_ball ha ha1 hpack_ext α k j h0'
      rw [sub_self, smul_zero, add_zero] at haff_c
      have hck : st_k.c j = c_ext k j := by simp [st_k, c_ext]
      rw [hFk_eq_ext, haff_x, hck, haff_c]
    let hex1 := cantor_tower_step hn ha ha1 hr₀ hδ hα rfl rfl hM_ge1
      hM_lb_grid hgrid_cond k st_k F_k hFk_aff
    let st1 : CantorTowerStage E M (k + 1) (δ_seq (k + 1)) := Classical.choose hex1
    have hst1 := Classical.choose_spec hex1
    let U_h' : ℕ → Set E := fun m ↦ if m = k + 1 then st1.U else ih.U m
    let c_h' : ℕ → ℕ → E := fun m ↦ if m = k + 1 then st1.c else ih.c m
    let r_h' : ℕ → ℕ → ℝ := fun m ↦ if m = k + 1 then st1.r else ih.r m
    let z_h' : ∀ m : ℕ, (Fin m → Fin M) → E := fun m ↦
      if hm : m = k + 1 then hm ▸ st1.z else ih.z m
    let idx_h' : ∀ m : ℕ, (Fin m → Fin M) → ℕ := fun m ↦
      if hm : m = k + 1 then hm ▸ st1.idx else ih.idx m
    have happrox_eq : ∀ m ≤ k,
        iteratedApprox c_h' r_h' a α (m + 1) = iteratedApprox ih.c ih.r a α (m + 1) := by
      intro m hm
      refine happrox_congr (m + 1)
        (fun j hj ↦ by
          have hjne : j ≠ k + 1 := by omega
          simpa [c_h', r_h', hjne] using (ih.packing j (by omega)).pairwise_disjoint)
        (fun j hj ↦ ?_)
      have hjne : j ≠ k + 1 := by omega
      simp [c_h', r_h', hjne]
    exact
      { U := U_h'
        c := c_h'
        r := r_h'
        z := z_h'
        idx := idx_h'
        isOpen_U := fun m hm ↦ by
          by_cases hmk : m = k + 1
          · subst hmk; simpa [U_h'] using st1.isOpen_U
          · simp [U_h', hmk, ih.isOpen_U m (by omega)]
        packing := fun m hm ↦ by
          by_cases hmk : m = k + 1
          · subst hmk; simpa [U_h', c_h', r_h'] using st1.packing
          · simp only [U_h', c_h', r_h', hmk, ↓reduceIte]
            exact ih.packing m (by omega)
        r_le := fun m hm j ↦ by
          by_cases hmk : m = k + 1
          · subst hmk; simpa [r_h'] using st1.r_le j
          · simp [r_h', hmk, ih.r_le m (by omega) j]
        uSucc := fun m hm ↦ by
          by_cases hmk : m = k
          · subst hmk
            simp only [U_h', c_h', r_h', ↓reduceIte, Nat.left_eq_add, one_ne_zero]
            exact hst1.1
          · have hmk0 : m ≠ k + 1 := by omega
            have hmk1 : m + 1 ≠ k + 1 := by omega
            simp only [U_h', c_h', r_h', hmk0, hmk1, ↓reduceIte]
            exact ih.uSucc m (by omega)
        idx_c := fun m hm w ↦ by
          by_cases hmk : m = k + 1
          · subst hmk; simp [c_h', z_h', idx_h', st1.idx_c w]
          · simp [c_h', z_h', idx_h', hmk, ih.idx_c m (by omega) w]
        idx_r := fun m hm w ↦ by
          by_cases hmk : m = k + 1
          · subst hmk; simp [r_h', idx_h', st1.idx_r w]
          · simp [r_h', idx_h', hmk, ih.idx_r m (by omega) w]
        cb_sub := fun m hm w ↦ by
          by_cases hmk : m = k + 1
          · subst hmk; simp [U_h', z_h', st1.cb_sub w]
          · simp [U_h', z_h', hmk, ih.cb_sub m (by omega) w]
        cb_disj := fun m hm ↦ by
          by_cases hmk : m = k + 1
          · subst hmk; simpa [z_h'] using st1.cb_disj
          · simp [z_h', hmk, ih.cb_disj m (by omega)]
        child_sub := fun m hm w i ↦ by
          by_cases hmk : m = k
          · subst hmk
            have h1 : z_h' (m + 1) = st1.z := by simp [z_h']
            have h2 : z_h' m = ih.z m := by simp [z_h']
            rw [h1, h2]
            exact hst1.2.1 w i
          · have hmk0 : m ≠ k + 1 := by omega
            have hmk1 : m + 1 ≠ k + 1 := by omega
            simp only [z_h', hmk0, hmk1, ↓reduceDIte]
            exact ih.child_sub m (by omega) w i
        child_sep := fun m hm w ↦ by
          by_cases hmk : m = k
          · subst hmk
            have h1 : z_h' (m + 1) = st1.z := by simp [z_h']
            rw [h1]
            exact hst1.2.2.1 w
          · simp [z_h', hmk, ih.child_sep m (by omega) w]
        center_lb := fun m hm w ↦ by
          rw [happrox_eq m (by omega)]
          by_cases hmk : m = k
          · subst hmk
            have h1 : z_h' (m + 1) = st1.z := by simp [z_h']
            rw [h1]
            have hw_snoc : Fin.snoc (Fin.init w) (w (Fin.last m)) = w := Fin.snoc_init_self w
            rw [← hw_snoc]
            exact hst1.2.2.2 (Fin.init w) (w (Fin.last m))
          · simp [z_h', hmk, ih.center_lb m (by omega) w] }
  let tower : ∀ k : ℕ, CantorTowerPrefix E a α c_T δ δ_seq M k := Nat.rec tower0 towerStep
  have htower_agree : ∀ (k m : ℕ), m ≤ k →
      (tower k).U m = (tower m).U m ∧
      (tower k).c m = (tower m).c m ∧
      (tower k).r m = (tower m).r m ∧
      (tower k).z m = (tower m).z m ∧
      (tower k).idx m = (tower m).idx m := by
    intro k
    induction k with
    | zero =>
      intro m hm
      cases Nat.le_zero.1 hm
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | succ k ih =>
      intro m hm
      rcases Nat.of_le_succ hm with hle | rfl
      · have hne : m ≠ k + 1 := by omega
        have hstep_eq : (tower (k + 1)).U m = (tower k).U m ∧
            (tower (k + 1)).c m = (tower k).c m ∧
            (tower (k + 1)).r m = (tower k).r m ∧
            (tower (k + 1)).z m = (tower k).z m ∧
            (tower (k + 1)).idx m = (tower k).idx m := by
          change (towerStep k (tower k)).U m = (tower k).U m ∧
            (towerStep k (tower k)).c m = (tower k).c m ∧
            (towerStep k (tower k)).r m = (tower k).r m ∧
            (towerStep k (tower k)).z m = (tower k).z m ∧
            (towerStep k (tower k)).idx m = (tower k).idx m
          dsimp [towerStep]
          exact ⟨ite_eq_right hne, ite_eq_right hne, ite_eq_right hne,
            dite_eq_right hne, dite_eq_right hne⟩
        obtain ⟨a1, a2, a3, a4, a5⟩ := ih m hle
        exact ⟨hstep_eq.1.trans a1, hstep_eq.2.1.trans a2, hstep_eq.2.2.1.trans a3,
          hstep_eq.2.2.2.1.trans a4, hstep_eq.2.2.2.2.trans a5⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  let U : ℕ → Set E := fun k ↦ (tower k).U k
  let c : ℕ → ℕ → E := fun k ↦ (tower k).c k
  let r : ℕ → ℕ → ℝ := fun k ↦ (tower k).r k
  let z_tree : ∀ k : ℕ, (Fin k → Fin M) → E := fun k ↦ (tower k).z k
  let idx : ∀ k : ℕ, (Fin k → Fin M) → ℕ := fun k ↦ (tower k).idx k
  have hU0 : U 0 = (Ω : Set E) := rfl
  have hUsucc : ∀ k, U (k + 1) = ⋃ j, ball (c k j) (a * r k j) := fun k ↦ by
    have h1 := (tower (k + 1)).uSucc k (Nat.lt_succ_self k)
    obtain ⟨_, e2, e3, _, _⟩ := htower_agree (k + 1) k (Nat.le_succ k)
    dsimp [U, c, r]
    rwa [← e2, ← e3]
  have hpack : ∀ k, IsExactBallPacking (U k) (c k) (r k) := fun k ↦
    (tower k).packing k le_rfl
  have hr_le : ∀ k j, r k j ≤ δ_seq k := fun k j ↦
    (tower k).r_le k le_rfl j
  have hidx_c : ∀ (k : ℕ) (w : Fin k → Fin M), c k (idx k w) = z_tree k w := fun k w ↦
    (tower k).idx_c k le_rfl w
  have hidx_r : ∀ (k : ℕ) (w : Fin k → Fin M), r k (idx k w) = δ_seq k := fun k w ↦
    (tower k).idx_r k le_rfl w
  have htree : IsSeparatedBallCantorTree z_tree δ_seq := by
    refine ⟨hδ_seq_pos, hδ_seq_anti, fun k w i ↦ ?_, fun k w ↦ ?_⟩
    · have h1 := (tower (k + 1)).child_sub k (Nat.lt_succ_self k) w i
      obtain ⟨_, _, _, e4, _⟩ := htower_agree (k + 1) k (Nat.le_succ k)
      dsimp [z_tree]
      rwa [← e4]
    · exact (tower (k + 1)).child_sep k (Nat.lt_succ_self k) w
  have hcantor_sub : cantorBallSet z_tree δ_seq ⊆ (Ω : Set E) := by
    intro x hx
    obtain ⟨w, hxw⟩ := (mem_cantorBallSet_iff.1 hx) 0
    exact (tower 0).cb_sub 0 le_rfl w hxw
  have hcenter_lb : ∀ (k : ℕ) (w : Fin (k + 1) → Fin M),
      c_T * (1 + δ) ^ k ≤ ‖iteratedApprox c r a α (k + 1) (z_tree (k + 1) w)‖ := by
    intro k w
    have h1 := (tower (k + 1)).center_lb k (Nat.lt_succ_self k) w
    have hcongr := happrox_congr (k + 1) (c₁ := (tower (k + 1)).c) (c₂ := c)
      (r₁ := (tower (k + 1)).r) (r₂ := r)
      (fun m hm ↦ ((tower (k + 1)).packing m (by omega)).pairwise_disjoint)
      fun m hm ↦ by
        obtain ⟨_, e2, e3, _, _⟩ := htower_agree (k + 1) m (by omega)
        exact ⟨e2, e3⟩
    dsimp [z_tree]
    rwa [← hcongr]
  -- Summability of the `W^{1, p}` step series.
  have hterm_eq : ∀ k : ℕ, a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ_seq k =
      r₀ * a ^ (-α) * (1 + δ) ^ k := fun k ↦ by
    dsimp [δ_seq, lam]
    rw [mul_pow, ← Real.rpow_natCast (a ^ α) k, ← Real.rpow_mul ha.le]
    have ha_merge : a ^ (-((k + 1 : ℕ) : ℝ) * α) * a ^ (α * (k : ℝ)) = a ^ (-α) := by
      rw [← Real.rpow_add ha]
      congr 1; push_cast; ring
    calc a ^ (-((k + 1 : ℕ) : ℝ) * α) * (r₀ * ((1 + δ) ^ k * a ^ (α * (k : ℝ))))
        = r₀ * (a ^ (-((k + 1 : ℕ) : ℝ) * α) * a ^ (α * (k : ℝ))) * (1 + δ) ^ k := by ring
      _ = r₀ * a ^ (-α) * (1 + δ) ^ k := by rw [ha_merge]
  have hsum_Lp : Summable (fun k : ℕ ↦
      a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ_seq k * (a ^ (k * finrank ℝ E)) ^ (1 / p)) := by
    have hgeom : Summable (fun k : ℕ ↦ r₀ * a ^ (-α) * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hgeom
    rw [hterm_eq k, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpow_eq : (1 + δ) ^ k * (a ^ (k * finrank ℝ E)) ^ (1 / p) =
        ((1 + δ) * a ^ ((finrank ℝ E : ℝ) / p)) ^ k := by
      rw [mul_pow]
      congr 1
      rw [← Real.rpow_natCast a (k * finrank ℝ E), Nat.cast_mul, ← Real.rpow_mul ha.le,
        ← Real.rpow_natCast (a ^ ((finrank ℝ E : ℝ) / p)) k, ← Real.rpow_mul ha.le]
      congr 1; ring
    rw [hpow_eq]
    exact pow_le_pow_left₀ (by positivity) hcond_Lp k
  refine ⟨a, r₀, lam, M, U, c, r, z_tree, idx, ha, ha_le_eighth, ha1, hr₀, hlam0, hlam1,
    by dsimp [lam, h1δ]; rw [h1δ],
    hM_ge2, hU0, hUsucc, hpack, hr_le, hidx_c, hidx_r, htree, hcantor_sub, ?_, ?_, ?_,
    ENNReal.ofReal_le_ofReal (le_max_left s_target 0), hdim_crit⟩
  · intro k w
    simpa only [c_T, h1δ] using hcenter_lb k w
  · simpa only [c_T, h1δ] using hcoeff_pos
  · simpa only [δ_seq] using hsum_Lp

end CantorPackingTower

end Papers.arxiv_2605_01535
