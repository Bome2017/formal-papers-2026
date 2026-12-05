module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Jin, Yixiao Qiao, "Topological entropy,
   mean dimension, and weakly equivalent flows", arXiv:2602.22643 (v1),
   https://arxiv.org/abs/2602.22643. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22643.PartitionEntropy
public import PaperLib.Dynamics.TopologicalEntropy.Symbolic

/-!
# Factor Monotonicity, Shift Entropy, and Discrete Cubes

This module formalizes Section 3.3 of Lei Jin and Yixiao Qiao, *Topological entropy, mean
dimension, and weakly equivalent flows* (`arXiv:2602.22643v1`), under standard Lean axioms:
factor monotonicity of partition topological entropy `topEntropyHomeo` under continuous surjective
semiconjugacy, the compatible dyadic shift metric `dyadicShiftDist` on $\mathbb{Z} \to A$,
exact partition topological entropy $\log 2$ for the full two-shift `Dynamics.twoSidedShift Bool`,
and exact $\varepsilon$-partition cardinalities on finite discrete $\ell^\infty$ cubes $A^n$.

## Main declarations

- `Papers.«arxiv-2602.22643».topEntropyHomeo_le_of_semiconj_surjective`: factor monotonicity of
  `topEntropyHomeo` under a continuous surjection intertwining two homeomorphisms on compact
  spaces.
- `Papers.«arxiv-2602.22643».dyadicShiftDist`,
  `Papers.«arxiv-2602.22643».dyadicShiftDist_def`,
  `Papers.«arxiv-2602.22643».isCompatibleMetric_dyadicShiftDist`: dyadic product metric on
  $\mathbb{Z} \to A$ and compatibility with the product topology for bounded compatible metrics.
- `Papers.«arxiv-2602.22643».topEntropyHomeo_twoSidedShift_bool`: exact evaluation
  `topEntropyHomeo (Dynamics.twoSidedShift Bool) = ENNReal.ofReal (Real.log 2)`.
- `Papers.«arxiv-2602.22643».partEps_pi_discrete`,
  `Papers.«arxiv-2602.22643».log_partEps_pi_discrete`,
  `Papers.«arxiv-2602.22643».partEps_pi_discrete_of_one_le`,
  `Papers.«arxiv-2602.22643».log_partEps_pi_discrete_of_one_le`: exact
  $\varepsilon$-partition cardinalities $(\# A)^n$ and logarithmic form $n \log(\# A)$ on
  discrete $\ell^\infty$ cubes $A^n$.

## Source correspondence

Corresponds to Section 3.3 ("How to use this definition?") of Lei Jin and Yixiao Qiao,
*Topological entropy, mean dimension, and weakly equivalent flows*, `arXiv:2602.22643v1`:
- Factor monotonicity proposition: `topEntropyHomeo_le_of_semiconj_surjective`.
- Full two-shift over $\{0, 1\}$: `dyadicShiftDist`, `dyadicShiftDist_def`,
  `isCompatibleMetric_dyadicShiftDist`, `topEntropyHomeo_twoSidedShift_bool`.
- Discrete $\ell^\infty$ cube lemma: `partEps_pi_discrete`, `log_partEps_pi_discrete`,
  `partEps_pi_discrete_of_one_le`, `log_partEps_pi_discrete_of_one_le`.

-/

public section

open Filter Function Set Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2602_22643

universe u v

/-! ### Factor monotonicity, dyadic shift metric, full two-shift, and discrete cubes -/

section FactorShiftAndCube

/-- **Factor monotonicity of partition topological entropy** under a continuous surjection
$\pi : X \to Y$ intertwining $T$ and $S$. -/
theorem topEntropyHomeo_le_of_semiconj_surjective {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {T : X ≃ₜ X} {S : Y ≃ₜ Y} {π : X → Y}
    (hπ_cont : Continuous π) (hπ_surj : Surjective π) (hconj : Semiconj π (⇑T) (⇑S)) :
    topEntropyHomeo S ≤ topEntropyHomeo T := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_isCompatibleMetric X
  apply sSup_le
  rintro _ ⟨ρ, hρ, ε, hε, rfl⟩
  have hρπ_cont : Continuous (fun p : X × X ↦ ρ (π p.1) (π p.2)) :=
    hρ.continuous.comp ((hπ_cont.comp continuous_fst).prodMk (hπ_cont.comp continuous_snd))
  obtain ⟨δ, hδ, himp⟩ := exists_pos_forall_lt_of_compact_continuous
    (f := fun x x' ↦ ρ (π x) (π x')) (g := d) (ε := ε)
    hρπ_cont hd.continuous fun x x' hge ↦ hd.dist_pos.mpr fun heq ↦ by
      rw [heq, hρ.dist_self] at hge; linarith
  have himp_le : ∀ x x' : X, d x x' ≤ δ / 2 → ρ (π x) (π x') ≤ ε :=
    fun x x' hle ↦ (himp x x' (hle.trans_lt (half_lt_self hδ))).le
  refine le_trans ?_ (le_sSup ⟨d, hd, δ / 2, half_pos hδ, rfl⟩)
  refine ENNReal.ofReal_le_ofReal <| le_of_tendsto_of_tendsto
    (tendsto_log_partEps_dynDist_div_atTop S.continuous hρ hε)
    (tendsto_log_partEps_dynDist_div_atTop T.continuous hd (half_pos hδ)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rcases isEmpty_or_nonempty X with hX_empty | hX_ne
  · let _ : IsEmpty Y := ⟨fun y ↦ hX_empty.false (hπ_surj y).choose⟩
    simp [partEps_of_isEmpty]
  · let _ : Nonempty Y := Nonempty.map π hX_ne
    choose sec hsec using hπ_surj
    have hpart_le : partEps (Dynamics.dynDist (⇑S) ρ n) ε ≤
        partEps (Dynamics.dynDist (⇑T) d n) (δ / 2) :=
      partEps_le_of_imp_le (hd.dynDist T.continuous hn) (half_pos hδ) (g := sec)
        fun y y' hle ↦ (Dynamics.dynDist_le_iff hn).mpr fun i hi ↦ by
          have h1 := hconj.iterate_right i (sec y)
          have h2 := hconj.iterate_right i (sec y')
          rw [hsec y] at h1
          rw [hsec y'] at h2
          rw [← h1, ← h2]
          exact himp_le _ _ ((Dynamics.dynDist_le_iff hn).mp hle i hi)
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr (partEps_pos (hρ.dynDist S.continuous hn) hε))
        (by exact_mod_cast hpart_le))
      (Nat.cast_nonneg n)

/-- **Dyadic shift metric** on $\mathbb{Z} \to A$:
$D(x, x') = \sum_{k=0}^\infty 2^{-k} \max_{i \in [-k, k]} d_A(x_i, x'_i)$. -/
noncomputable def dyadicShiftDist {A : Type u} (dA : A → A → ℝ) (x x' : ℤ → A) : ℝ :=
  ∑' k : ℕ, ((Finset.Icc (-(k : ℤ)) (k : ℤ)).sup'
    (Finset.nonempty_Icc.mpr (by omega)) fun i ↦ dA (x i) (x' i)) / (2 : ℝ) ^ k

/-- Definitional formula for `dyadicShiftDist`. -/
theorem dyadicShiftDist_def {A : Type u} (dA : A → A → ℝ) (x x' : ℤ → A) :
    dyadicShiftDist dA x x' =
      ∑' k : ℕ, ((Finset.Icc (-(k : ℤ)) (k : ℤ)).sup'
        (Finset.nonempty_Icc.mpr (by omega)) fun i ↦ dA (x i) (x' i)) / (2 : ℝ) ^ k := by
  rfl

private lemma summable_dyadicShiftTerm (M : ℝ) : Summable (fun k : ℕ ↦ M / (2 : ℝ) ^ k) := by
  simpa [div_eq_mul_inv] using
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2⁻¹ : ℝ) < 1)).mul_left M

/-- Compatibility of `dyadicShiftDist dA` with the product topology on $\mathbb{Z} \to A$ for
any bounded compatible metric $d_A$ on $A$. -/
theorem isCompatibleMetric_dyadicShiftDist {A : Type u} [TopologicalSpace A]
    {dA : A → A → ℝ} (hdA : TopologicalSpace.IsCompatibleMetric dA)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ a b : A, dA a b ≤ M) :
    TopologicalSpace.IsCompatibleMetric (dyadicShiftDist dA) := by
  let w : (ℤ → A) → (ℤ → A) → ℕ → ℝ := fun x x' k ↦
    (Finset.Icc (-(k : ℤ)) (k : ℤ)).sup' (Finset.nonempty_Icc.mpr (by omega))
      fun i ↦ dA (x i) (x' i)
  have hw_nn : ∀ x x' k, 0 ≤ w x x' k := fun x x' k ↦
    (hdA.nonneg (x 0) (x' 0)).trans
      (Finset.le_sup' (fun i ↦ dA (x i) (x' i)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have hw_le : ∀ x x' k, w x x' k ≤ M := fun x x' k ↦
    Finset.sup'_le _ _ fun i _ ↦ hbdd (x i) (x' i)
  have hsum : ∀ x x', Summable (fun k : ℕ ↦ w x x' k / (2 : ℝ) ^ k) := fun x x' ↦
    Summable.of_nonneg_of_le (fun k ↦ div_nonneg (hw_nn x x' k) (by positivity))
      (fun k ↦ div_le_div_of_nonneg_right (hw_le x x' k) (by positivity))
      (summable_dyadicShiftTerm M)
  refine
    { nonneg := fun x x' ↦ tsum_nonneg fun k ↦ div_nonneg (hw_nn x x' k) (by positivity)
      dist_self := fun x ↦ by
        have h0 : ∀ k, w x x k = 0 := fun k ↦ le_antisymm
          (Finset.sup'_le _ _ fun i _ ↦ (hdA.dist_self (x i)).le) (hw_nn x x k)
        rw [dyadicShiftDist_def]
        have hterm0 : ∀ k : ℕ, ((Finset.Icc (-(k : ℤ)) (k : ℤ)).sup'
            (Finset.nonempty_Icc.mpr (by omega)) fun i ↦ dA (x i) (x i)) / (2 : ℝ) ^ k = 0 :=
          fun k ↦ by change w x x k / (2 : ℝ) ^ k = 0; rw [h0 k, zero_div]
        simp_rw [hterm0, tsum_zero]
      dist_comm := fun x x' ↦ by
        rw [dyadicShiftDist_def, dyadicShiftDist_def]
        congr 1; ext k; congr 2; exact funext fun i ↦ hdA.dist_comm (x i) (x' i)
      dist_triangle := fun x y z ↦ by
        have htri_k : ∀ k, w x z k / (2 : ℝ) ^ k ≤
            w x y k / (2 : ℝ) ^ k + w y z k / (2 : ℝ) ^ k := fun k ↦ by
          rw [← add_div]
          refine div_le_div_of_nonneg_right (Finset.sup'_le _ _ fun i hi ↦ ?_) (by positivity)
          exact (hdA.dist_triangle (x i) (y i) (z i)).trans (add_le_add
            (Finset.le_sup' (fun j ↦ dA (x j) (y j)) hi)
            (Finset.le_sup' (fun j ↦ dA (y j) (z j)) hi))
        exact ((hsum x z).tsum_le_tsum htri_k ((hsum x y).add (hsum y z))).trans_eq
          ((hsum x y).tsum_add (hsum y z))
      eq_of_dist_eq_zero := fun {x x'} h0 ↦ funext fun i ↦ by
        let k : ℕ := i.natAbs
        have hi : i ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hle : dA (x i) (x' i) / (2 : ℝ) ^ k ≤ dyadicShiftDist dA x x' :=
          (div_le_div_of_nonneg_right (Finset.le_sup' (fun j ↦ dA (x j) (x' j)) hi)
            (by positivity)).trans
            ((hsum x x').le_tsum k fun m _ ↦ div_nonneg (hw_nn x x' m) (by positivity))
        rw [h0] at hle
        have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        exact hdA.eq_of_dist_eq_zero (le_antisymm
          (by simpa using (div_le_iff₀ hpow).mp hle) (hdA.nonneg _ _))
      isOpen_iff := fun U ↦ ⟨fun hU x hxU ↦ ?_, fun h ↦ isOpen_iff_mem_nhds.mpr fun x hxU ↦ ?_⟩ }
  · rw [isOpen_pi_iff] at hU
    obtain ⟨I, V, hV, hxU_sub⟩ := hU x hxU
    by_cases hI : I.Nonempty
    · choose r hr_pos hr_sub using fun i : I ↦
        (hdA.isOpen_iff (V i.1)).mp (hV i.1 i.2).1 (x i.1) (hV i.1 i.2).2
      let _ : Nonempty I := hI.to_subtype
      let r_min : ℝ := Finset.univ.inf' Finset.univ_nonempty r
      have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hr_pos i
      let K : ℕ := I.sup Int.natAbs
      refine ⟨r_min / (2 : ℝ) ^ K, div_pos hr_min_pos (by positivity),
        fun y hy ↦ hxU_sub fun i hi ↦ ?_⟩
      have hiK : i ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
        have : i.natAbs ≤ K := Finset.le_sup (f := Int.natAbs) hi
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hterm : dA (y i) (x i) / (2 : ℝ) ^ K ≤ dyadicShiftDist dA y x :=
        (div_le_div_of_nonneg_right (Finset.le_sup' (fun j ↦ dA (y j) (x j)) hiK)
          (by positivity)).trans
          ((hsum y x).le_tsum K fun m _ ↦ div_nonneg (hw_nn y x m) (by positivity))
      have hpow : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      have hlt_min : dA (y i) (x i) < r_min :=
        (div_lt_div_iff_of_pos_right hpow).mp (hterm.trans_lt hy)
      exact hr_sub ⟨i, hi⟩ (y i) (hlt_min.trans_le (Finset.inf'_le r (Finset.mem_univ ⟨i, hi⟩)))
    · rw [Finset.not_nonempty_iff_eq_empty] at hI
      subst hI
      exact ⟨1, zero_lt_one, fun _ _ ↦ hxU_sub fun _ hi ↦ by simp at hi⟩
  · obtain ⟨r, hr, hball⟩ := h x hxU
    have hpow_lim : Tendsto (fun N : ℕ ↦ (2 * M) / (2 : ℝ) ^ N) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul (2 * M)
    obtain ⟨N, hN⟩ := (hpow_lim.eventually (gt_mem_nhds (half_pos hr))).exists
    let δ : ℝ := r / 4
    have hδ : 0 < δ := by positivity
    let S : Set (ℤ → A) :=
      ⋂ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (fun y : ℤ → A ↦ y i) ⁻¹' {a : A | dA (x i) a < δ}
    have hS_open : IsOpen S := isOpen_biInter_finset fun i _ ↦
      ((hdA.isOpen_iff _).mpr fun a ha ↦ ⟨δ - dA (x i) a, sub_pos.mpr ha, fun b hb ↦ by
        change dA (x i) a < δ at ha
        change dA (x i) b < δ
        linarith [hdA.dist_triangle (x i) a b, hdA.dist_comm a b]⟩).preimage
        (continuous_apply i)
    refine mem_of_superset (hS_open.mem_nhds (mem_iInter₂.mpr fun i _ ↦ by
      change dA (x i) (x i) < δ; rw [hdA.dist_self]; exact hδ)) fun y hyS ↦ hball y ?_
    rw [dyadicShiftDist_def, ← (hsum y x).sum_add_tsum_nat_add (N + 1)]
    have hhead : ∑ k ∈ Finset.range (N + 1), w y x k / (2 : ℝ) ^ k ≤ 2 * δ := by
      have hterm_le : ∀ k ∈ Finset.range (N + 1),
          w y x k / (2 : ℝ) ^ k ≤ δ / (2 : ℝ) ^ k :=
        fun k hk ↦ div_le_div_of_nonneg_right (Finset.sup'_le _ _ fun i hi ↦ by
          rw [Finset.mem_range] at hk; rw [Finset.mem_Icc] at hi
          have hiN : i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [hdA.dist_comm]; exact (mem_iInter₂.mp hyS i hiN).le) (by positivity)
      calc ∑ k ∈ Finset.range (N + 1), w y x k / (2 : ℝ) ^ k
          ≤ ∑ k ∈ Finset.range (N + 1), δ * ((2⁻¹ : ℝ) ^ k) :=
            (Finset.sum_le_sum hterm_le).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by
              rw [div_eq_mul_inv, inv_pow])
        _ = δ * ∑ k ∈ Finset.range (N + 1), (2⁻¹ : ℝ) ^ k := (Finset.mul_sum ..).symm
        _ ≤ 2 * δ := by
            rw [geom_sum_eq (by norm_num : (2⁻¹ : ℝ) ≠ 1)]
            have hnn : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (N + 1) := by positivity
            have hsum_le : ((2⁻¹ : ℝ) ^ (N + 1) - 1) / ((2⁻¹ : ℝ) - 1) ≤ 2 :=
              (div_le_iff_of_neg (by norm_num)).mpr (by linarith)
            exact (mul_le_mul_of_nonneg_left hsum_le hδ.le).trans_eq (by ring)
    have htail : (∑' k : ℕ, w y x (k + (N + 1)) / (2 : ℝ) ^ (k + (N + 1))) ≤
        (2 * M) / (2 : ℝ) ^ (N + 1) := by
      have hsub := ((hsum y x).comp_injective (add_left_injective (N + 1))).tsum_le_tsum
        (fun k ↦ div_le_div_of_nonneg_right (hw_le y x (k + (N + 1))) (by positivity))
        ((summable_dyadicShiftTerm M).comp_injective (add_left_injective (N + 1)))
      refine hsub.trans_eq ?_
      have heq : (fun k : ℕ ↦ M / (2 : ℝ) ^ (k + (N + 1))) =
          fun k : ℕ ↦ (M / (2 : ℝ) ^ (N + 1)) * (2⁻¹ : ℝ) ^ k := funext fun k ↦ by
        rw [pow_add, ← div_div, div_eq_mul_inv, inv_pow]; ring
      rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    have hpow_le : (2 * M) / (2 : ℝ) ^ (N + 1) ≤ (2 * M) / (2 : ℝ) ^ N :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ N))
    dsimp [δ] at hhead; linarith

/-- **Exact partition topological entropy of the full two-shift**:
`topEntropyHomeo (Dynamics.twoSidedShift Bool) = ENNReal.ofReal (Real.log 2)`. -/
theorem topEntropyHomeo_twoSidedShift_bool :
    topEntropyHomeo (Dynamics.twoSidedShift Bool) = ENNReal.ofReal (Real.log 2) := by
  let d01 : Bool → Bool → ℝ := fun a b ↦ if a = b then 0 else 1
  have hd01 : TopologicalSpace.IsCompatibleMetric d01 := isCompatibleMetric_discrete_indicator
  have hD : TopologicalSpace.IsCompatibleMetric (dyadicShiftDist d01) :=
    isCompatibleMetric_dyadicShiftDist hd01 zero_le_one fun _ _ ↦ by
      dsimp [d01]; split_ifs <;> norm_num
  have hsum_pair : ∀ y y' : ℤ → Bool, Summable (fun k : ℕ ↦
      ((Finset.Icc (-(k : ℤ)) (k : ℤ)).sup' (Finset.nonempty_Icc.mpr (by omega))
        fun j ↦ d01 (y j) (y' j)) / (2 : ℝ) ^ k) := fun y y' ↦
    Summable.of_nonneg_of_le
      (fun k ↦ div_nonneg ((hd01.nonneg (y 0) (y' 0)).trans
        (Finset.le_sup' (fun j ↦ d01 (y j) (y' j)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)))
        (by positivity))
      (fun k ↦ div_le_div_of_nonneg_right (Finset.sup'_le _ _ fun _ _ ↦ by
        dsimp [d01]; split_ifs <;> norm_num) (by positivity))
      (summable_dyadicShiftTerm 1)
  have hterm0 : ∀ x x' : ℤ → Bool, d01 (x 0) (x' 0) ≤ dyadicShiftDist d01 x x' := fun x x' ↦ by
    rw [dyadicShiftDist_def]
    simpa [d01] using (hsum_pair x x').le_tsum 0 fun m _ ↦ div_nonneg
      ((hd01.nonneg (x 0) (x' 0)).trans
        (Finset.le_sup' (fun i ↦ d01 (x i) (x' i)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)))
      (by positivity)
  have hscale : ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      partScaleEntropy (⇑(Dynamics.twoSidedShift Bool)) (dyadicShiftDist d01) ε = Real.log 2 :=
    fun {ε} hε _ ↦ by
      obtain ⟨N, hN⟩ : ∃ N : ℕ, (2 : ℝ) / (2 : ℝ) ^ N ≤ ε := by
        have hlim : Tendsto (fun N : ℕ ↦ (2 : ℝ) / (2 : ℝ) ^ N) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
              (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul 2
        exact ((hlim.eventually (gt_mem_nhds hε)).mono fun _ h ↦ h.le).exists
      have hlower : ∀ {n : ℕ}, 0 < n →
          2 ^ n ≤ partEps (Dynamics.dynDist (⇑(Dynamics.twoSidedShift Bool))
            (dyadicShiftDist d01) n) ε := fun {n} hn ↦ by
        obtain ⟨f, hf⟩ := exists_isEpsPartition_fin_partEps
          (hD.dynDist (Dynamics.twoSidedShift Bool).continuous hn) hε
        let emb : (Fin n → Bool) → (ℤ → Bool) := fun w k ↦
          if hk : 0 ≤ k ∧ k < (n : ℤ) then w ⟨k.toNat, by omega⟩ else false
        have hinj : Injective (f ∘ emb) := fun w w' heq ↦ funext fun i ↦ by
          have h0 := (hterm0 _ _).trans
            ((Dynamics.dynDist_le_iff hn).mp (hf (emb w) (emb w') heq) i.1 i.2)
          rw [Dynamics.twoSidedShift_iterate_apply, Dynamics.twoSidedShift_iterate_apply,
            zero_add] at h0
          have hi_b : 0 ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) < (n : ℤ) :=
            ⟨Nat.cast_nonneg i.1, Nat.cast_lt.mpr i.2⟩
          simp only [emb, hi_b, and_self, ↓reduceDIte, Int.toNat_natCast, Fin.eta] at h0
          by_contra hne; simp [d01, hne] at h0; linarith
        simpa using Fintype.card_le_of_injective (f ∘ emb) hinj
      have hupper : ∀ {n : ℕ}, 0 < n →
          partEps (Dynamics.dynDist (⇑(Dynamics.twoSidedShift Bool))
            (dyadicShiftDist d01) n) ε ≤ 2 ^ (n + 2 * N) := fun {n} hn ↦ by
        let proj : (ℤ → Bool) → (Fin (n + 2 * N) → Bool) := fun x j ↦ x ((j.1 : ℤ) - (N : ℤ))
        have hpart : IsEpsPartition (Dynamics.dynDist (⇑(Dynamics.twoSidedShift Bool))
            (dyadicShiftDist d01) n) ε proj := fun x x' heq ↦
          (Dynamics.dynDist_le_iff hn).mpr fun i hi ↦ by
            let y := (⇑(Dynamics.twoSidedShift Bool))^[i] x
            let y' := (⇑(Dynamics.twoSidedShift Bool))^[i] x'
            have hagree : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), y k = y' k := fun k hk ↦ by
              rw [Finset.mem_Icc] at hk
              dsimp [y, y']
              rw [Dynamics.twoSidedShift_iterate_apply, Dynamics.twoSidedShift_iterate_apply]
              let idx : Fin (n + 2 * N) := ⟨(k + (i : ℤ) + (N : ℤ)).toNat, by omega⟩
              have hidx : (idx.1 : ℤ) - (N : ℤ) = k + (i : ℤ) := by dsimp [idx]; omega
              simpa [proj, hidx] using congr_fun heq idx
            rw [dyadicShiftDist_def, ← (hsum_pair y y').sum_add_tsum_nat_add (N + 1)]
            have hhead0 : ∑ k ∈ Finset.range (N + 1),
                ((Finset.Icc (-(k : ℤ)) (k : ℤ)).sup' (Finset.nonempty_Icc.mpr (by omega))
                  fun j ↦ d01 (y j) (y' j)) / (2 : ℝ) ^ k = 0 :=
              Finset.sum_eq_zero fun k hk ↦ by
                rw [Finset.mem_range] at hk
                have hsup0 : ((Finset.Icc (-(k : ℤ)) (k : ℤ)).sup'
                    (Finset.nonempty_Icc.mpr (by omega)) fun j ↦ d01 (y j) (y' j)) = 0 :=
                  le_antisymm (Finset.sup'_le _ _ fun j hj ↦ by
                    rw [Finset.mem_Icc] at hj
                    rw [hagree j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), hd01.dist_self])
                    ((hd01.nonneg (y 0) (y' 0)).trans (Finset.le_sup'
                      (fun j ↦ d01 (y j) (y' j)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)))
                rw [hsup0, zero_div]
            rw [hhead0, zero_add]
            have hsub :=
              ((hsum_pair y y').comp_injective (add_left_injective (N + 1))).tsum_le_tsum
                (fun k ↦ div_le_div_of_nonneg_right (Finset.sup'_le _ _ fun j _ ↦
                  show d01 (y j) (y' j) ≤ 1 by dsimp [d01]; split_ifs <;> norm_num)
                  (by positivity))
                ((summable_dyadicShiftTerm 1).comp_injective (add_left_injective (N + 1)))
            have htail : (∑' k : ℕ, (1 : ℝ) / (2 : ℝ) ^ (k + (N + 1))) =
                (2 : ℝ) / (2 : ℝ) ^ (N + 1) := by
              have heq' : (fun k : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (k + (N + 1))) =
                  fun k : ℕ ↦ ((1 : ℝ) / (2 : ℝ) ^ (N + 1)) * (2⁻¹ : ℝ) ^ k := funext fun k ↦ by
                rw [pow_add, ← div_div, div_eq_mul_inv, inv_pow]; ring
              rw [heq', tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
            have hpow_le : (2 : ℝ) / (2 : ℝ) ^ (N + 1) ≤ (2 : ℝ) / (2 : ℝ) ^ N :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity)
                (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ N))
            exact (hsub.trans_eq htail).trans (hpow_le.trans hN)
        simpa using partEps_le_card_of_isEpsPartition hpart
      have htend := tendsto_log_partEps_dynDist_div_atTop
        (Dynamics.twoSidedShift Bool).continuous hD hε
      have hlow_lim : Real.log 2 ≤
          partScaleEntropy (⇑(Dynamics.twoSidedShift Bool)) (dyadicShiftDist d01) ε :=
        ge_of_tendsto htend <| (eventually_gt_atTop 0).mono fun n hn ↦ by
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          have hlog : (n : ℝ) * Real.log 2 ≤ Real.log (partEps (Dynamics.dynDist
              (⇑(Dynamics.twoSidedShift Bool)) (dyadicShiftDist d01) n) ε : ℝ) := by
            rw [← Real.log_pow]
            exact Real.log_le_log (by positivity) (by exact_mod_cast hlower hn)
          exact (le_div_iff₀ hn_pos).mpr (by linarith)
      have haux : Tendsto (fun n : ℕ ↦ Real.log 2 + (2 * (N : ℝ) * Real.log 2) / (n : ℝ))
          atTop (𝓝 (Real.log 2 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at haux
      refine le_antisymm (le_of_tendsto_of_tendsto htend haux ?_) hlow_lim
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hcast : (partEps (Dynamics.dynDist (⇑(Dynamics.twoSidedShift Bool))
          (dyadicShiftDist d01) n) ε : ℝ) ≤ (2 : ℝ) ^ (n + 2 * N) := by exact_mod_cast hupper hn
      have hlog := (Real.log_le_log (Nat.cast_pos.mpr (partEps_pos
        (hD.dynDist (Dynamics.twoSidedShift Bool).continuous hn) hε)) hcast).trans_eq
        (by rw [Real.log_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat])
      exact (div_le_div_of_nonneg_right hlog hn_pos.le).trans_eq (by field_simp [hn_pos.ne'])
  exact tendsto_nhds_unique
    (tendsto_partScaleEntropy_nhdsGT_zero (Dynamics.twoSidedShift Bool) hD)
    (tendsto_const_nhds.congr' (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ by
      dsimp only; rw [hscale hε.1 hε.2]))

/-- **Exact $\varepsilon$-partition cardinality on a finite discrete $\ell^\infty$ cube**
$A^n$: $\mathrm{part}_\varepsilon(A^n, d_{\ell^\infty}) = (\# A)^n$. -/
theorem partEps_pi_discrete {A : Type u} [TopologicalSpace A] [CompactSpace A] [Fintype A]
    {dA : A → A → ℝ} (hdA : TopologicalSpace.IsCompatibleMetric dA)
    {ε : ℝ} (hε : 0 < ε) (hsep : ∀ a b : A, a ≠ b → ε < dA a b) {n : ℕ} (hn : 0 < n) :
    partEps (fun x y : Fin n → A ↦
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i ↦ dA (x i) (y i)) ε =
      Fintype.card A ^ n := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let dπ : (Fin n → A) → (Fin n → A) → ℝ := fun x y ↦
    Finset.univ.sup' Finset.univ_nonempty fun i ↦ dA (x i) (y i)
  have hdπ : TopologicalSpace.IsCompatibleMetric dπ :=
    TopologicalSpace.IsCompatibleMetric.pi fun _ ↦ hdA
  refine le_antisymm ((partEps_le_card_of_isEpsPartition (f := id) fun x _ h ↦ by
      subst h; exact (Finset.sup'_le _ _ fun i _ ↦ (hdA.dist_self (x i)).le).trans hε.le).trans_eq
      (by simp)) ?_
  obtain ⟨f, hf⟩ := exists_isEpsPartition_fin_partEps hdπ hε
  have hinj : Injective f := fun x x' heq ↦ funext fun i ↦ by
    by_contra hne
    exact (hsep (x i) (x' i) hne).not_ge
      ((Finset.le_sup' (fun j ↦ dA (x j) (x' j)) (Finset.mem_univ i)).trans (hf x x' heq))
  simpa using Fintype.card_le_of_injective f hinj

/-- Logarithmic form of `partEps_pi_discrete`:
$\log \mathrm{part}_\varepsilon(A^n, d_{\ell^\infty}) = n \log(\# A)$. -/
theorem log_partEps_pi_discrete {A : Type u} [TopologicalSpace A] [CompactSpace A] [Fintype A]
    {dA : A → A → ℝ} (hdA : TopologicalSpace.IsCompatibleMetric dA)
    {ε : ℝ} (hε : 0 < ε) (hsep : ∀ a b : A, a ≠ b → ε < dA a b) {n : ℕ} (hn : 0 < n) :
    Real.log (partEps (fun x y : Fin n → A ↦
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i ↦ dA (x i) (y i)) ε : ℝ) =
      (n : ℝ) * Real.log (Fintype.card A : ℝ) := by
  rw [partEps_pi_discrete hdA hε hsep hn, Nat.cast_pow, Real.log_pow]

/-- Exact $\varepsilon$-partition cardinality on a finite discrete $\ell^\infty$ cube $A^n$ when
distinct points of $A$ have $d_A$-distance at least $1$ and $0 < \varepsilon < 1$. -/
theorem partEps_pi_discrete_of_one_le {A : Type u} [TopologicalSpace A] [CompactSpace A]
    [Fintype A] {dA : A → A → ℝ} (hdA : TopologicalSpace.IsCompatibleMetric dA)
    (hsep : ∀ a b : A, a ≠ b → 1 ≤ dA a b) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {n : ℕ}
    (hn : 0 < n) :
    partEps (fun x y : Fin n → A ↦
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i ↦ dA (x i) (y i)) ε =
      Fintype.card A ^ n :=
  partEps_pi_discrete hdA hε0 (fun a b hab ↦ hε1.trans_le (hsep a b hab)) hn

/-- Logarithmic $\varepsilon$-partition cardinality on a finite discrete $\ell^\infty$ cube $A^n$
when distinct points of $A$ have $d_A$-distance at least $1$ and $0 < \varepsilon < 1$. -/
theorem log_partEps_pi_discrete_of_one_le {A : Type u} [TopologicalSpace A] [CompactSpace A]
    [Fintype A] {dA : A → A → ℝ} (hdA : TopologicalSpace.IsCompatibleMetric dA)
    (hsep : ∀ a b : A, a ≠ b → 1 ≤ dA a b) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {n : ℕ}
    (hn : 0 < n) :
    Real.log (partEps (fun x y : Fin n → A ↦
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i ↦ dA (x i) (y i)) ε : ℝ) =
      (n : ℝ) * Real.log (Fintype.card A : ℝ) :=
  log_partEps_pi_discrete hdA hε0 (fun a b hab ↦ hε1.trans_le (hsep a b hab)) hn

end FactorShiftAndCube

end Papers.arxiv_2602_22643
