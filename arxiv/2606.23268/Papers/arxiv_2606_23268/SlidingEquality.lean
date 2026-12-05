module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragomir Grozev, Nikolai Nikolov, "On
   Ulam's Segment Motion Problem", arXiv:2606.23268, https://arxiv.org/abs/2606.23268. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23268.Defs

/-!
# Characterization of Equality in the Endpoint-Displacement Lower Bound

This module formalizes Section 2 of Dragomir Grozev and Nikolai Nikolov, *"On Ulam's Segment
Motion Problem"* (`arXiv:2606.23268`): Theorem 1, characterizing
when two unit segments $A_0 B_0$ and $A_1 B_1$ in $\mathbb{R}^d$ admit a continuous rigid
motion achieving the endpoint-displacement lower bound
$L(A_0 B_0, A_1 B_1) = \|A_1 - A_0\| + \|B_1 - B_0\|$.

All results in this module are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2606_23268

open Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

public section

/-! ### Shortest-Path Characterization of Endpoint Trajectories -/

/-- If a Lipschitz trajectory on $[0, 1]$ has zero length, then it is constant on $[0, 1]$. -/
theorem trajectoryLength_eq_zero_imp_const {d : ℕ} {X : ℝ → EuclideanSpace ℝ (Fin d)}
    (hX : ∃ K : ℝ≥0, LipschitzOnWith K X (Icc (0 : ℝ) 1))
    (h0 : trajectoryLength X = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, X t = X 0 := by
  have hbv : BoundedVariationOn X (Icc (0 : ℝ) 1) := boundedVariationOn_of_lipschitz hX
  have hvar0 : eVariationOn X (Icc (0 : ℝ) 1) = 0 := by
    rw [trajectoryLength_def] at h0
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hbv
  intro t ht
  have hed : edist (X 0) (X t) ≤ eVariationOn X (Icc (0 : ℝ) 1) :=
    eVariationOn.edist_le X ⟨le_rfl, zero_le_one⟩ ht
  rw [hvar0, nonpos_iff_eq_zero] at hed
  exact (edist_eq_zero.mp hed).symm

private lemma norm_chain_le_trajectoryLength {d : ℕ} {X : ℝ → EuclideanSpace ℝ (Fin d)}
    (hbv : BoundedVariationOn X (Icc (0 : ℝ) 1))
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
    ‖X s - X 0‖ + ‖X t - X s‖ + ‖X 1 - X t‖ ≤ trajectoryLength X := by
  let u : ℕ → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then s else if i = 2 then t else 1
  have hu_mono : Monotone u := by
    intro i j hij
    rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;>
      simp [u] at hij ⊢ <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hu_mem : ∀ i, u i ∈ Icc (0 : ℝ) 1 := fun i ↦ by
    rcases i with _ | _ | _ | i <;> simp [u, hs, ht]
  have hsum := eVariationOn.sum_le (f := X) (n := 3) hu_mono hu_mem
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, u,
    edist_dist, dist_eq_norm] at hsum
  rw [trajectoryLength_def, ← ENNReal.ofReal_le_iff_le_toReal hbv,
    ENNReal.ofReal_add (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _),
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact hsum

/-- If a Lipschitz trajectory $X : [0, 1] \to \mathbb{R}^d$ with $X(1) \ne X(0)$ achieves the
straight-line lower bound $L(X) = \|X(1) - X(0)\|$, then $X$ moves continuously and
monotonically along the segment from $X(0)$ to $X(1)$. -/
theorem trajectoryLength_eq_norm_sub_imp_monotone_line {d : ℕ}
    {X : ℝ → EuclideanSpace ℝ (Fin d)}
    (hX : ∃ K : ℝ≥0, LipschitzOnWith K X (Icc (0 : ℝ) 1))
    (hne : X 1 ≠ X 0) (hlen : trajectoryLength X = ‖X 1 - X 0‖) :
    ∃ α : ℝ → ℝ,
      ContinuousOn α (Icc (0 : ℝ) 1) ∧
      MonotoneOn α (Icc (0 : ℝ) 1) ∧
      α 0 = 0 ∧
      α 1 = ‖X 1 - X 0‖ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, X t = X 0 + α t • (‖X 1 - X 0‖⁻¹ • (X 1 - X 0)) := by
  have hbv : BoundedVariationOn X (Icc (0 : ℝ) 1) := boundedVariationOn_of_lipschitz hX
  set L : ℝ := ‖X 1 - X 0‖
  have hLpos : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set e : EuclideanSpace ℝ (Fin d) := L⁻¹ • (X 1 - X 0)
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLpos.le), inv_mul_cancel₀ hLpos.ne']
  have hLe : L • e = X 1 - X 0 := by simp [e, smul_smul, mul_inv_cancel₀ hLpos.ne']
  let α : ℝ → ℝ := fun t ↦ ‖X t - X 0‖
  have hα_line : ∀ t ∈ Icc (0 : ℝ) 1, X t = X 0 + α t • e := fun t ht ↦ by
    have hchain := norm_chain_le_trajectoryLength hbv ht ht le_rfl
    rw [sub_self, norm_zero, add_zero, hlen] at hchain
    set v : EuclideanSpace ℝ (Fin d) := X t - X 0
    set w : EuclideanSpace ℝ (Fin d) := X 1 - X t
    have hin : ⟪v, e⟫ + ⟪w, e⟫ = L := by
      have hvw : v + w = L • e := by rw [hLe]; simp [v, w]
      rw [← inner_add_left, hvw, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
    have hv_le : ⟪v, e⟫ ≤ ‖v‖ := by simpa [he] using real_inner_le_norm v e
    have hw_le : ⟪w, e⟫ ≤ ‖w‖ := by simpa [he] using real_inner_le_norm w e
    have hv_eq : ⟪v, e⟫ = ‖v‖ := by linarith
    have hdiff_sq : ‖v - ‖v‖ • e‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, hv_eq, norm_smul,
        Real.norm_of_nonneg (norm_nonneg v), he, mul_one]; ring
    have hsub : X t - X 0 = α t • e :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
    calc X t = X 0 + (X t - X 0) := by abel
      _ = X 0 + α t • e := by rw [hsub]
  have hα_le : ∀ t ∈ Icc (0 : ℝ) 1, α t ≤ L := fun t ht ↦ by
    have hchain := norm_chain_le_trajectoryLength hbv ht ht le_rfl
    rw [sub_self, norm_zero, add_zero, hlen] at hchain
    linarith [norm_nonneg (X 1 - X t)]
  refine ⟨α, ((continuousOn_of_lipschitz hX).sub continuousOn_const).norm, ?_,
    by simp [α], by simp [α, L], hα_line⟩
  intro s hs t ht hst
  have hchain := norm_chain_le_trajectoryLength hbv hs ht hst
  rw [hlen] at hchain
  have hts : ‖X t - X s‖ = |α t - α s| := by
    have hsub : X t - X s = (α t - α s) • e := by rw [hα_line t ht, hα_line s hs]; module
    rw [hsub, norm_smul, Real.norm_eq_abs, he, mul_one]
  have h1t : ‖X 1 - X t‖ = L - α t := by
    have hsub : X 1 - X t = (L - α t) • e := by
      calc X 1 - X t = (X 1 - X 0) - (X t - X 0) := by abel
        _ = L • e - (X 0 + α t • e - X 0) := by rw [← hLe, hα_line t ht]
        _ = (L - α t) • e := by module
    rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hα_le t ht)), he, mul_one]
  linarith [neg_le_abs (α t - α s)]

private lemma trajectoryLength_of_monotone_line {d : ℕ}
    (X₀ e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1) (α : ℝ → ℝ)
    (hmono : MonotoneOn α (Icc (0 : ℝ) 1))
    (hlip : ∃ K : ℝ≥0, LipschitzOnWith K (fun t ↦ X₀ + α t • e) (Icc (0 : ℝ) 1)) :
    trajectoryLength (fun t ↦ X₀ + α t • e) = α 1 - α 0 := by
  set X : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ X₀ + α t • e
  have hα01 : α 0 ≤ α 1 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hlow : α 1 - α 0 ≤ trajectoryLength X := by
    have h := norm_sub_le_trajectoryLength (boundedVariationOn_of_lipschitz hlip)
    have hdiff : X 1 - X 0 = (α 1 - α 0) • e := by simp [X]; module
    rwa [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hα01), he, mul_one] at h
  have hup : eVariationOn X (Icc (0 : ℝ) 1) ≤ ENNReal.ofReal (α 1 - α 0) := by
    rw [eVariationOn]
    refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
    have hterm : ∀ i ∈ Finset.range n,
        edist (X (u (i + 1))) (X (u i)) = ENNReal.ofReal (α (u (i + 1)) - α (u i)) := fun i _ ↦ by
      have hle : α (u i) ≤ α (u (i + 1)) := hmono (hus i) (hus (i + 1)) (hu (Nat.le_succ i))
      have hd : X (u (i + 1)) - X (u i) = (α (u (i + 1)) - α (u i)) • e := by simp [X]; module
      rw [edist_dist, dist_eq_norm, hd, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hle),
        he, mul_one]
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
      sub_nonneg.mpr (hmono (hus i) (hus (i + 1)) (hu (Nat.le_succ i)))),
      Finset.sum_range_sub (fun i ↦ α (u i)) n]
    exact ENNReal.ofReal_le_ofReal (by
      linarith [hmono ⟨le_rfl, zero_le_one⟩ (hus 0) (hus 0).1,
        hmono (hus n) ⟨zero_le_one, le_rfl⟩ (hus n).2])
  exact le_antisymm (by
    rw [trajectoryLength_def]; exact ENNReal.toReal_le_of_le_ofReal (sub_nonneg.mpr hα01) hup) hlow

/-! ### Symmetry and Edge Cases -/

private def SegmentMotion.swap {d : ℕ} {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)}
    (M : SegmentMotion A₀ B₀ A₁ B₁) : SegmentMotion B₀ A₀ B₁ A₁ where
  A := M.B; B := M.A
  A_zero := M.B_zero; A_one := M.B_one; B_zero := M.A_zero; B_one := M.A_one
  unit_dist := fun t ht ↦ by rw [norm_sub_rev]; exact M.unit_dist t ht
  lipschitz_A := M.lipschitz_B; lipschitz_B := M.lipschitz_A

private lemma SegmentMotion.swap_totalLength {d : ℕ} {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)}
    (M : SegmentMotion A₀ B₀ A₁ B₁) : M.swap.totalLength = M.totalLength := by
  rw [totalLength_def, totalLength_def, add_comm]; rfl

private lemma motion_eq_endpoints_eq_totalLength {d : ℕ}
    {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)}
    (M : SegmentMotion A₀ B₀ A₁ B₁) (hM : M.totalLength = ‖A₁ - A₀‖ + ‖B₁ - B₀‖) :
    trajectoryLength M.A = ‖A₁ - A₀‖ ∧ trajectoryLength M.B = ‖B₁ - B₀‖ := by
  have hA := norm_sub_le_trajectoryLength M.boundedVariationOn_A
  have hB := norm_sub_le_trajectoryLength M.boundedVariationOn_B
  rw [M.A_zero, M.A_one] at hA; rw [M.B_zero, M.B_one] at hB
  rw [SegmentMotion.totalLength_def] at hM
  exact ⟨by linarith, by linarith⟩

private lemma motion_monotone_A {d : ℕ} {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)}
    (M : SegmentMotion A₀ B₀ A₁ B₁) (hAne : A₁ ≠ A₀) (hLA : trajectoryLength M.A = ‖A₁ - A₀‖) :
    ∃ α : ℝ → ℝ, ContinuousOn α (Icc (0 : ℝ) 1) ∧ MonotoneOn α (Icc (0 : ℝ) 1) ∧
      α 0 = 0 ∧ α 1 = ‖A₁ - A₀‖ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, M.A t = A₀ + α t • (‖A₁ - A₀‖⁻¹ • (A₁ - A₀)) := by
  have hne : M.A 1 ≠ M.A 0 := by rw [M.A_one, M.A_zero]; exact hAne
  have hlen : trajectoryLength M.A = ‖M.A 1 - M.A 0‖ := by rw [M.A_one, M.A_zero]; exact hLA
  obtain ⟨α, hcont, hmono, h0, h1, hline⟩ :=
    trajectoryLength_eq_norm_sub_imp_monotone_line M.lipschitz_A hne hlen
  rw [M.A_one, M.A_zero] at h1 hline
  exact ⟨α, hcont, hmono, h0, h1, hline⟩

private lemma case_fixed_A {d : ℕ} {A₀ B₀ B₁ : EuclideanSpace ℝ (Fin d)}
    (h₀ : IsUnitSegment A₀ B₀) (h₁ : IsUnitSegment A₀ B₁) (hBne : B₁ ≠ B₀) :
    (∃ M : SegmentMotion A₀ B₀ A₀ B₁, M.totalLength = ‖A₀ - A₀‖ + ‖B₁ - B₀‖) ↔
      0 ≤ ⟪A₀ - A₀, B₀ - A₀⟫ * ⟪A₀ - A₀, B₁ - A₀⟫ ∧
      0 ≤ ⟪B₁ - B₀, B₀ - A₀⟫ * ⟪B₁ - B₀, B₁ - A₀⟫ := by
  set u₀ : EuclideanSpace ℝ (Fin d) := B₀ - A₀
  set u₁ : EuclideanSpace ℝ (Fin d) := B₁ - A₀
  have hu₀ : ‖u₀‖ = 1 := h₀.norm_sub
  have hu₁ : ‖u₁‖ = 1 := h₁.norm_sub
  have hdiff : u₁ - u₀ = B₁ - B₀ := by simp [u₀, u₁]
  have hinner_lt : ⟪u₁, u₀⟫ < 1 := by
    have hpos : 0 < ‖u₁ - u₀‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (by rw [hdiff]; exact sub_ne_zero.mpr hBne))
    have hsq : ‖u₁ - u₀‖ ^ 2 = 2 - 2 * ⟪u₁, u₀⟫ := by rw [norm_sub_sq_real, hu₁, hu₀]; ring
    linarith
  have hRHS_false : ¬ (0 ≤ ⟪B₁ - B₀, u₀⟫ * ⟪B₁ - B₀, u₁⟫) := by
    have h1 : ⟪B₁ - B₀, u₀⟫ = ⟪u₁, u₀⟫ - 1 := by
      rw [← hdiff, inner_sub_left, real_inner_self_eq_norm_sq, hu₀, one_pow]
    have h2 : ⟪B₁ - B₀, u₁⟫ = 1 - ⟪u₁, u₀⟫ := by
      rw [← hdiff, inner_sub_left, real_inner_self_eq_norm_sq, hu₁, one_pow, real_inner_comm u₁ u₀]
    rw [h1, h2]; nlinarith
  have hLHS_false : ¬ ∃ M : SegmentMotion A₀ B₀ A₀ B₁,
      M.totalLength = ‖A₀ - A₀‖ + ‖B₁ - B₀‖ := by
    rintro ⟨M, hM⟩
    obtain ⟨hLA, hLB⟩ := motion_eq_endpoints_eq_totalLength M hM
    rw [sub_self, norm_zero] at hLA
    have hAconst : ∀ t ∈ Icc (0 : ℝ) 1, M.A t = A₀ := fun t ht ↦ by
      rw [trajectoryLength_eq_zero_imp_const M.lipschitz_A hLA t ht, M.A_zero]
    obtain ⟨β, hβcont, _, hβ0, hβ1, hβline⟩ := motion_monotone_A M.swap hBne hLB
    obtain ⟨t, ht, hβt⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hβcont
      (by rw [hβ0, hβ1]; exact ⟨by positivity, by linarith [norm_nonneg (B₁ - B₀)]⟩ :
        ‖B₁ - B₀‖ / 2 ∈ Icc (β 0) (β 1))
    have hpos : 0 < ‖B₁ - B₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hBne)
    have hBt : M.B t = B₀ + (1 / 2 : ℝ) • (B₁ - B₀) := by
      have hBt' : M.B t = B₀ + β t • (‖B₁ - B₀‖⁻¹ • (B₁ - B₀)) := hβline t ht
      rw [hBt', hβt, smul_smul]; congr 1; field_simp [hpos.ne']
    have hdir : M.B t - M.A t = (1 / 2 : ℝ) • (u₀ + u₁) := by
      rw [hBt, hAconst t ht]; simp only [u₀, u₁]; module
    have hnorm1 : ‖M.B t - M.A t‖ ^ 2 = 1 := by rw [M.unit_dist t ht, one_pow]
    have hnorm_mid : ‖M.B t - M.A t‖ ^ 2 = (1 + ⟪u₁, u₀⟫) / 2 := by
      rw [hdir, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), mul_pow,
        norm_add_sq_real, hu₀, hu₁, real_inner_comm u₁ u₀]; ring
    linarith
  exact ⟨fun h ↦ (hLHS_false h).elim, fun h ↦ (hRHS_false h.2).elim⟩

private lemma case_parallel {d : ℕ} {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)}
    (h₀ : IsUnitSegment A₀ B₀) (h₁ : IsUnitSegment A₁ B₁)
    (hAne : A₁ ≠ A₀) (hBne : B₁ ≠ B₀)
    (hpar : |⟪‖A₁ - A₀‖⁻¹ • (A₁ - A₀), ‖B₁ - B₀‖⁻¹ • (B₁ - B₀)⟫| = 1) :
    (∃ M : SegmentMotion A₀ B₀ A₁ B₁, M.totalLength = ‖A₁ - A₀‖ + ‖B₁ - B₀‖) ↔
      0 ≤ ⟪A₁ - A₀, B₀ - A₀⟫ * ⟪A₁ - A₀, B₁ - A₁⟫ ∧
      0 ≤ ⟪B₁ - B₀, B₀ - A₀⟫ * ⟪B₁ - B₀, B₁ - A₁⟫ := by
  set a : ℝ := ‖A₁ - A₀‖
  set b : ℝ := ‖B₁ - B₀‖
  have ha : 0 < a := norm_pos_iff.mpr (sub_ne_zero.mpr hAne)
  have hb : 0 < b := norm_pos_iff.mpr (sub_ne_zero.mpr hBne)
  set eA : EuclideanSpace ℝ (Fin d) := a⁻¹ • (A₁ - A₀)
  set eB : EuclideanSpace ℝ (Fin d) := b⁻¹ • (B₁ - B₀)
  have heA : ‖eA‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), inv_mul_cancel₀ ha.ne']
  have heB : ‖eB‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le), inv_mul_cancel₀ hb.ne']
  have hAeA : A₁ - A₀ = a • eA := by simp [eA, smul_smul, mul_inv_cancel₀ ha.ne']
  have hBeB : B₁ - B₀ = b • eB := by simp [eB, smul_smul, mul_inv_cancel₀ hb.ne']
  have hσ : ∃ σ : ℝ, eB = σ • eA := by
    rcases eq_or_eq_neg_of_abs_eq hpar with hpos | hneg
    · refine ⟨1, ?_⟩
      have hsq : ‖eB - eA‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, heB, heA, real_inner_comm eA eB, hpos]; ring
      rw [one_smul]; exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    · refine ⟨-1, ?_⟩
      have hsq : ‖eB + eA‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, heB, heA, real_inner_comm eA eB, hneg]; ring
      rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  rcases hσ with ⟨σ, heB_eq⟩
  set δ : ℝ := σ * b
  have hBeA : B₁ - B₀ = δ • eA := by rw [hBeB, heB_eq, smul_smul]; simp [δ, mul_comm]
  set u₀ : EuclideanSpace ℝ (Fin d) := B₀ - A₀
  set u₁ : EuclideanSpace ℝ (Fin d) := B₁ - A₁
  set c₀ : ℝ := ⟪eA, u₀⟫
  set w : EuclideanSpace ℝ (Fin d) := u₀ - c₀ • eA
  have hw_orth : ⟪eA, w⟫ = 0 := by simp [w, inner_sub_right, real_inner_smul_right, heA, c₀]
  have hnorm_orth : ∀ t : ℝ, ‖t • eA + w‖ ^ 2 = t ^ 2 + ‖w‖ ^ 2 := fun t ↦ by
    rw [norm_add_sq_real, norm_smul t eA, Real.norm_eq_abs, heA, mul_one, sq_abs,
      real_inner_smul_left, hw_orth, mul_zero, mul_zero, add_zero]
  have hu₀_sq : c₀ ^ 2 + ‖w‖ ^ 2 = 1 := by
    have h1 : u₀ = c₀ • eA + w := by simp [w]
    have h2 : ‖u₀‖ ^ 2 = 1 := by rw [h₀.norm_sub, one_pow]
    rwa [h1, hnorm_orth] at h2
  have hu₁_eq : u₁ = (c₀ + δ - a) • eA + w := by
    have : u₁ = u₀ + (B₁ - B₀) - (A₁ - A₀) := by simp [u₀, u₁]
    rw [this, hBeA, hAeA]; simp only [w]; module
  have hu₁_sq : (c₀ + δ - a) ^ 2 + ‖w‖ ^ 2 = 1 := by
    have h2 : ‖u₁‖ ^ 2 = 1 := by rw [h₁.norm_sub, one_pow]
    rwa [hu₁_eq, hnorm_orth] at h2
  have hfac : (δ - a) * (2 * c₀ + (δ - a)) = 0 := by linarith
  by_cases hδ_eq : δ = a
  · have hBA_eq : B₁ - B₀ = A₁ - A₀ := by rw [hBeA, hδ_eq, ← hAeA]
    have hu_eq : u₁ = u₀ := by rw [hu₁_eq, hδ_eq]; simp [w]
    refine ⟨fun _ ↦ by rw [hu_eq]; exact ⟨mul_self_nonneg _, mul_self_nonneg _⟩, fun _ ↦ ?_⟩
    have hlip_line : ∀ P : EuclideanSpace ℝ (Fin d),
        ∃ K : ℝ≥0, LipschitzOnWith K (fun t : ℝ ↦ P + (t * a) • eA) (Icc (0 : ℝ) 1) := fun P ↦ by
      refine ⟨⟨a, ha.le⟩, fun x _ y _ ↦ ?_⟩
      rw [edist_dist, dist_eq_norm, edist_dist, Real.dist_eq]
      have hd : (P + (x * a) • eA) - (P + (y * a) • eA) = ((x - y) * a) • eA := by module
      rw [hd, norm_smul, Real.norm_eq_abs, heA, mul_one, abs_mul, abs_of_pos ha, mul_comm,
        ENNReal.ofReal_mul ha.le, ENNReal.ofReal_eq_coe_nnreal ha.le]; rfl
    refine ⟨{
      A := fun t ↦ A₀ + (t * a) • eA, B := fun t ↦ B₀ + (t * a) • eA
      A_zero := by simp, A_one := by simp [← hAeA]
      B_zero := by simp, B_one := by simp [← hAeA, ← hBA_eq]
      unit_dist := fun t _ ↦ by
        have : (B₀ + (t * a) • eA) - (A₀ + (t * a) • eA) = B₀ - A₀ := by abel
        rw [this, h₀.norm_sub]
      lipschitz_A := hlip_line A₀, lipschitz_B := hlip_line B₀
    }, ?_⟩
    rw [SegmentMotion.totalLength_def]
    have hmono : MonotoneOn (fun t : ℝ ↦ t * a) (Icc (0 : ℝ) 1) :=
      fun _ _ _ _ hxy ↦ mul_le_mul_of_nonneg_right hxy ha.le
    have hLA := trajectoryLength_of_monotone_line A₀ eA heA (fun t ↦ t * a) hmono (hlip_line A₀)
    have hLB := trajectoryLength_of_monotone_line B₀ eA heA (fun t ↦ t * a) hmono (hlip_line B₀)
    have hab_eq : b = a := congrArg norm hBA_eq
    simp only [one_mul, zero_mul, sub_zero] at hLA hLB; linarith
  · have hδa_ne : δ - a ≠ 0 := sub_ne_zero.mpr hδ_eq
    have hflip : 2 * c₀ + (δ - a) = 0 := (mul_eq_zero.mp hfac).resolve_left hδa_ne
    have hc₀_ne : c₀ ≠ 0 := fun hc0 ↦ hδa_ne (by linarith)
    have hu₁_inner : ⟪eA, u₁⟫ = -c₀ := by
      rw [hu₁_eq, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, heA, hw_orth]
      linarith
    have hRHS_false : ¬ (0 ≤ ⟪A₁ - A₀, u₀⟫ * ⟪A₁ - A₀, u₁⟫) := by
      have h1 : ⟪A₁ - A₀, u₀⟫ = a * c₀ := by conv_lhs => rw [hAeA]; rw [real_inner_smul_left]
      have h2 : ⟪A₁ - A₀, u₁⟫ = a * -c₀ := by
        conv_lhs => rw [hAeA]; rw [real_inner_smul_left, hu₁_inner]
      rw [h1, h2]; nlinarith [sq_pos_of_ne_zero (mul_ne_zero ha.ne' hc₀_ne)]
    have hLHS_false : ¬ ∃ M : SegmentMotion A₀ B₀ A₁ B₁, M.totalLength = a + b := by
      rintro ⟨M, hM⟩
      obtain ⟨hLA, hLB⟩ := motion_eq_endpoints_eq_totalLength M hM
      obtain ⟨αA, _, _, _, _, hαAline⟩ := motion_monotone_A M hAne hLA
      obtain ⟨βB, _, _, _, _, hβBline⟩ := motion_monotone_A M.swap hBne hLB
      have hcont_f : ContinuousOn (fun t ↦ ⟪eA, M.dirVec t⟫) (Icc (0 : ℝ) 1) :=
        continuousOn_const.inner M.continuousOn_dirVec
      have hzero_in : ∃ t ∈ Icc (0 : ℝ) 1, ⟪eA, M.dirVec t⟫ = 0 := by
        rcases lt_or_gt_of_ne hc₀_ne with hlt0 | hgt0
        · refine intermediate_value_Icc zero_le_one hcont_f ?_
          rw [M.dirVec_zero, M.dirVec_one, hu₁_inner]; exact ⟨hlt0.le, by linarith⟩
        · refine intermediate_value_Icc' zero_le_one hcont_f ?_
          rw [M.dirVec_zero, M.dirVec_one, hu₁_inner]; exact ⟨by linarith, hgt0.le⟩
      obtain ⟨t, ht, htz⟩ := hzero_in
      have hdir_decomp : M.dirVec t = (c₀ + σ * βB t - αA t) • eA + w := by
        have hAt : M.A t = A₀ + αA t • eA := hαAline t ht
        have hBt : M.B t = B₀ + βB t • eB := hβBline t ht
        rw [SegmentMotion.dirVec_apply, hAt, hBt, heB_eq]; simp only [w, u₀]; module
      have hcoeff0 : c₀ + σ * βB t - αA t = 0 := by
        rw [hdir_decomp, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          heA, hw_orth] at htz; linarith
      have hnorm_t : ‖M.dirVec t‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [hdir_decomp, hcoeff0, zero_smul, zero_add]
      rw [M.norm_dirVec ht, one_pow] at hnorm_t
      exact hc₀_ne (sq_eq_zero_iff.mp (by linarith [hu₀_sq]))
    exact ⟨fun h ↦ (hLHS_false h).elim, fun h ↦ (hRHS_false h.1).elim⟩

/-! ### Non-Parallel Case: Circle Parametrization and Sector Lemma -/

private lemma strictMonoOn_cos_pi_two_pi : StrictMonoOn Real.cos (Icc Real.pi (2 * Real.pi)) := by
  intro x hx y hy hxy
  have h := Real.strictAntiOn_cos ⟨by linarith [hy.2], by linarith [hy.1]⟩
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith : 2 * Real.pi - y < 2 * Real.pi - x)
  rwa [Real.cos_two_pi_sub, Real.cos_two_pi_sub] at h

private lemma lipschitzOnWith_cos_affine (R ψ₀ ψ₁ δ : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun t : ℝ ↦ R * Real.cos ((1 - t) * ψ₀ + t * ψ₁ - δ))
      (Icc (0 : ℝ) 1) := by
  let f : ℝ → ℝ := fun t ↦ R * Real.cos ((1 - t) * ψ₀ + t * ψ₁ - δ)
  let K : ℝ≥0 := ⟨R * |ψ₁ - ψ₀|, mul_nonneg hR (abs_nonneg _)⟩
  have hderiv : ∀ t : ℝ, HasDerivAt f (R * (-Real.sin ((1 - t) * ψ₀ + t * ψ₁ - δ) * (ψ₁ - ψ₀)))
      t := fun t ↦ by
    have ha : HasDerivAt (fun s : ℝ ↦ (1 - s) * ψ₀ + s * ψ₁ - δ) (ψ₁ - ψ₀) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * ψ₀) (-ψ₀) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const ψ₀
      have h2 : HasDerivAt (fun s : ℝ ↦ s * ψ₁) ψ₁ t := by
        simpa using (hasDerivAt_id t).mul_const ψ₁
      convert (h1.add h2).sub_const δ using 1; ring
    exact (Real.hasDerivAt_cos _ |>.comp t ha).const_mul R
  refine ⟨K, (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_deriv_le
    (fun t _ ↦ (hderiv t).differentiableAt) (fun t _ ↦ ?_)⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, (hderiv t).deriv]
  change |R * (-Real.sin ((1 - t) * ψ₀ + t * ψ₁ - δ) * (ψ₁ - ψ₀))| ≤ R * |ψ₁ - ψ₀|
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hR]
  calc R * (|Real.sin ((1 - t) * ψ₀ + t * ψ₁ - δ)| * |ψ₁ - ψ₀|)
      ≤ R * (1 * |ψ₁ - ψ₀|) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)) hR
    _ = R * |ψ₁ - ψ₀| := by ring

private lemma unit_circle_lift {c s_α R α s r : ℝ}
    (hR : 0 < R) (hsα : 0 < s_α) (hsα_sq : s_α ^ 2 = 1 - c ^ 2)
    (hcosα : Real.cos α = c) (hsinα : Real.sin α = s_α)
    (hcirc : (1 - c ^ 2) * s ^ 2 + (r - c * s) ^ 2 = (1 - c ^ 2) * R ^ 2) :
    ∃ φ ∈ Icc 0 (2 * Real.pi),
      R * Real.cos φ = s ∧ R * Real.cos (φ - α) = r ∧
      R * s_α * Real.sin φ = r - c * s ∧ R * s_α * Real.sin (φ - α) = c * r - s := by
  have h1mc2_pos : 0 < 1 - c ^ 2 := by nlinarith [hsα, hsα_sq]
  have hs_sq_le : s ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (r - c * s)]
  have hsR_mem : s / R ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, le_div_iff₀ hR, div_le_iff₀ hR]; constructor <;> nlinarith
  set θ : ℝ := Real.arccos (s / R)
  have hθ_mem : θ ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcos_θ : Real.cos θ = s / R := Real.cos_arccos hsR_mem.1 hsR_mem.2
  have hsin_θ_sq : (R * s_α * Real.sin θ) ^ 2 = (r - c * s) ^ 2 := by
    have hsin_sq : Real.sin θ ^ 2 = 1 - (s / R) ^ 2 := by
      rw [← hcos_θ]; linarith [Real.sin_sq_add_cos_sq θ]
    calc (R * s_α * Real.sin θ) ^ 2
        = R ^ 2 * (1 - c ^ 2) * (1 - (s / R) ^ 2) := by rw [← hsα_sq, ← hsin_sq]; ring
      _ = (1 - c ^ 2) * R ^ 2 - (1 - c ^ 2) * s ^ 2 := by field_simp [hR.ne']
      _ = (r - c * s) ^ 2 := by linarith
  have hsin_θ_nn : 0 ≤ R * s_α * Real.sin θ :=
    mul_nonneg (mul_pos hR hsα).le (Real.sin_nonneg_of_mem_Icc hθ_mem)
  let φ : ℝ := if 0 ≤ r - c * s then θ else 2 * Real.pi - θ
  have hφ_mem : φ ∈ Icc 0 (2 * Real.pi) := by
    dsimp only [φ]; split_ifs
    · exact ⟨hθ_mem.1, by linarith [hθ_mem.2, Real.pi_pos]⟩
    · exact ⟨by linarith [hθ_mem.2, Real.pi_pos], by linarith [hθ_mem.1]⟩
  have hcos_φ : Real.cos φ = s / R := by
    dsimp only [φ]; split_ifs
    · exact hcos_θ
    · rw [Real.cos_two_pi_sub, hcos_θ]
  have hsin_φ : R * s_α * Real.sin φ = r - c * s := by
    dsimp only [φ]; split_ifs with hge
    · nlinarith [hsin_θ_sq, hsin_θ_nn]
    · rw [Real.sin_two_pi_sub]; nlinarith [hsin_θ_sq, hsin_θ_nn]
  have hRcos : R * Real.cos φ = s := by rw [hcos_φ, mul_div_cancel₀ _ hR.ne']
  have hRcos_α : R * Real.cos (φ - α) = r := by
    rw [Real.cos_sub, hcosα, hsinα]
    calc R * (Real.cos φ * c + Real.sin φ * s_α)
        = (R * Real.cos φ) * c + R * s_α * Real.sin φ := by ring
      _ = r := by rw [hRcos, hsin_φ]; ring
  have hRsin_α : R * s_α * Real.sin (φ - α) = c * r - s := by
    have h1 := Real.cos_add (φ - α) α; rw [sub_add_cancel, hcosα, hsinα] at h1
    have h2 : s_α * Real.sin (φ - α) = c * Real.cos (φ - α) - Real.cos φ := by linarith
    calc R * s_α * Real.sin (φ - α)
        = R * (s_α * Real.sin (φ - α)) := by ring
      _ = c * (R * Real.cos (φ - α)) - R * Real.cos φ := by rw [h2]; ring
      _ = c * r - s := by rw [hRcos_α, hRcos]
  exact ⟨φ, hφ_mem, hRcos, hRcos_α, hsin_φ, hRsin_α⟩

private lemma exists_monotone_circle_arc {α φ₀ φ₁ : ℝ}
    (hα0 : 0 < α) (hαπ : α < Real.pi)
    (hφ₀ : φ₀ ∈ Icc 0 (2 * Real.pi)) (hφ₁ : φ₁ ∈ Icc 0 (2 * Real.pi))
    (hcos : Real.cos φ₀ < Real.cos φ₁) (hcosα : Real.cos (φ₀ - α) < Real.cos (φ₁ - α))
    (hsin : 0 ≤ Real.sin φ₀ * Real.sin φ₁) (hsinα : 0 ≤ Real.sin (φ₀ - α) * Real.sin (φ₁ - α)) :
    ∃ ψ₀ ψ₁ : ℝ,
      Real.cos ψ₀ = Real.cos φ₀ ∧ Real.cos (ψ₀ - α) = Real.cos (φ₀ - α) ∧
      Real.cos ψ₁ = Real.cos φ₁ ∧ Real.cos (ψ₁ - α) = Real.cos (φ₁ - α) ∧
      ((ψ₀ ∈ Icc α Real.pi ∧ ψ₁ ∈ Icc α Real.pi ∧ ψ₁ < ψ₀) ∨
       (ψ₀ ∈ Icc (Real.pi + α) (2 * Real.pi) ∧
        ψ₁ ∈ Icc (Real.pi + α) (2 * Real.pi) ∧ ψ₀ < ψ₁)) := by
  have hφ₀_gt0 : 0 < φ₀ := lt_of_le_of_ne hφ₀.1 fun h ↦ by
    rw [← h, Real.cos_zero] at hcos; linarith [Real.cos_le_one φ₁]
  have hφ₀_lt2π : φ₀ < 2 * Real.pi := lt_of_le_of_ne hφ₀.2 fun h ↦ by
    rw [h, Real.cos_two_pi] at hcos; linarith [Real.cos_le_one φ₁]
  have hφ₀_ne_α : φ₀ ≠ α := fun h ↦ by
    rw [h, sub_self, Real.cos_zero] at hcosα; linarith [Real.cos_le_one (φ₁ - α)]
  have hφ₁_ne_πα : φ₁ ≠ Real.pi + α := fun h ↦ by
    have : φ₁ - α = Real.pi := by linarith
    rw [this, Real.cos_pi] at hcosα; linarith [Real.neg_one_le_cos (φ₀ - α)]
  have hsin_neg_sub : ∀ x ∈ Ioo (-Real.pi) 0, Real.sin x < 0 := fun x hx ↦ by
    have := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.2] : 0 < -x) (by linarith [hx.1])
    rw [Real.sin_neg] at this; linarith
  have hsin_neg_2π : ∀ x ∈ Ioo Real.pi (2 * Real.pi), Real.sin x < 0 := fun x hx ↦ by
    have := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1] : 0 < x - Real.pi) (by linarith [hx.2])
    rw [Real.sin_sub_pi] at this; linarith
  by_cases h1 : φ₀ < α
  · have hs1 : 0 ≤ Real.sin φ₁ :=
      nonneg_of_mul_nonneg_right hsin (Real.sin_pos_of_pos_of_lt_pi hφ₀_gt0 (by linarith))
    have hsa1 : Real.sin (φ₁ - α) ≤ 0 :=
      nonpos_of_mul_nonneg_right hsinα (hsin_neg_sub (φ₀ - α) ⟨by linarith, by linarith⟩)
    have hφ₁_le_π : φ₁ ≤ Real.pi ∨ φ₁ = 2 * Real.pi := by
      by_contra h; push Not at h; linarith [hsin_neg_2π φ₁ ⟨h.1, lt_of_le_of_ne hφ₁.2 h.2⟩]
    rcases hφ₁_le_π with hle | h2π
    · have hφ₁_le_α : φ₁ ≤ α := by
        by_contra hgt; push Not at hgt
        linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < φ₁ - α) (by linarith)]
      have hlt : φ₁ < φ₀ := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hlt'
        · exact lt_irrefl _ hcos
        · linarith [Real.strictAntiOn_cos ⟨hφ₀.1, by linarith⟩ ⟨hφ₁.1, by linarith⟩ hlt']
      rw [← Real.cos_neg (φ₁ - α), neg_sub, ← Real.cos_neg (φ₀ - α), neg_sub] at hcosα
      linarith [Real.strictAntiOn_cos ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith [hφ₁.1]⟩ (by linarith : α - φ₀ < α - φ₁)]
    · rw [h2π, Real.cos_two_pi_sub, ← Real.cos_neg (φ₀ - α), neg_sub] at hcosα
      linarith [Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨hα0.le, hαπ.le⟩
        (by linarith : α - φ₀ < α)]
  · push Not at h1
    have hφ₀_gt_α : α < φ₀ := lt_of_le_of_ne h1 hφ₀_ne_α.symm
    by_cases h2 : φ₀ ≤ Real.pi
    · have hsa1 : 0 ≤ Real.sin (φ₁ - α) :=
        nonneg_of_mul_nonneg_right hsinα (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      have hφ₁_ge_α : α ≤ φ₁ := by
        by_contra hlt; push Not at hlt
        linarith [hsin_neg_sub (φ₁ - α) ⟨by linarith [hφ₁.1], by linarith⟩]
      have hφ₁_le_πα : φ₁ ≤ Real.pi + α := by
        by_contra hgt; push Not at hgt
        linarith [hsin_neg_2π (φ₁ - α) ⟨by linarith, by linarith [hφ₁.2]⟩]
      have hφ₁_le_π : φ₁ ≤ Real.pi := by
        by_contra hgt; push Not at hgt
        have hφ₁_lt_πα : φ₁ < Real.pi + α := lt_of_le_of_ne hφ₁_le_πα hφ₁_ne_πα
        linarith [Real.strictAntiOn_cos ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ (by linarith : φ₀ - α < φ₁ - α)]
      have hφ₁_lt_φ₀ : φ₁ < φ₀ := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hlt'
        · exact lt_irrefl _ hcos
        · linarith [Real.strictAntiOn_cos ⟨by linarith, h2⟩ ⟨by linarith [hφ₁.1], hφ₁_le_π⟩ hlt']
      exact ⟨φ₀, φ₁, rfl, rfl, rfl, rfl,
        Or.inl ⟨⟨hφ₀_gt_α.le, h2⟩, ⟨hφ₁_ge_α, hφ₁_le_π⟩, hφ₁_lt_φ₀⟩⟩
    · push Not at h2
      have hs1 : Real.sin φ₁ ≤ 0 :=
        nonpos_of_mul_nonneg_right hsin (hsin_neg_2π φ₀ ⟨h2, hφ₀_lt2π⟩)
      let ψ₁ : ℝ := if φ₁ = 0 then 2 * Real.pi else φ₁
      have hψ₁_trig : Real.cos ψ₁ = Real.cos φ₁ ∧ Real.cos (ψ₁ - α) = Real.cos (φ₁ - α) ∧
          Real.sin (ψ₁ - α) = Real.sin (φ₁ - α) := by
        dsimp only [ψ₁]; split_ifs with h0
        · subst h0; simp [Real.cos_two_pi_sub, Real.sin_two_pi_sub]
        · exact ⟨rfl, rfl, rfl⟩
      have hψ₁_mem : ψ₁ ∈ Icc Real.pi (2 * Real.pi) := by
        dsimp only [ψ₁]; split_ifs with h0
        · exact ⟨by linarith [Real.pi_pos], le_rfl⟩
        · refine ⟨?_, hφ₁.2⟩; by_contra hlt; push Not at hlt
          linarith [Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hφ₁.1 (Ne.symm h0)) hlt]
      have hφ₀_lt_ψ₁ : φ₀ < ψ₁ := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hlt'
        · rw [← hψ₁_trig.1] at hcos; exact lt_irrefl _ hcos
        · have hm := strictMonoOn_cos_pi_two_pi hψ₁_mem ⟨h2.le, hφ₀.2⟩ hlt'
          rw [hψ₁_trig.1] at hm; linarith
      by_cases h3 : φ₀ < Real.pi + α
      · have hsa1 : 0 ≤ Real.sin (ψ₁ - α) := by
          rw [hψ₁_trig.2.2]
          exact nonneg_of_mul_nonneg_right hsinα
            (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
        have hψ₁_le_πα : ψ₁ ≤ Real.pi + α := by
          by_contra hgt; push Not at hgt
          linarith [hsin_neg_2π (ψ₁ - α) ⟨by linarith, by linarith [hψ₁_mem.2]⟩]
        have hcosα_gt : Real.cos (ψ₁ - α) < Real.cos (φ₀ - α) :=
          Real.strictAntiOn_cos ⟨by linarith, by linarith⟩
            ⟨by linarith [hψ₁_mem.1], by linarith⟩ (by linarith)
        rw [hψ₁_trig.2.1] at hcosα_gt; linarith
      · push Not at h3
        exact ⟨φ₀, ψ₁, rfl, rfl, hψ₁_trig.1, hψ₁_trig.2.1,
          Or.inr ⟨⟨h3, hφ₀.2⟩, ⟨by linarith, hψ₁_mem.2⟩, hφ₀_lt_ψ₁⟩⟩

private lemma nonparallel_sign_of_monotone_radius {c h2 R : ℝ}
    (h1mc2 : 0 < 1 - c ^ 2) (hR : 0 < R) (hR_mul : (1 - c ^ 2) * R ^ 2 = 1 - h2)
    {f ρ : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc (0 : ℝ) 1))
    (hρ_mono : MonotoneOn ρ (Icc (0 : ℝ) 1))
    (hid : ∀ t ∈ Icc (0 : ℝ) 1, (1 - c ^ 2) * (ρ t) ^ 2 + (f t) ^ 2 = 1 - h2) :
    0 ≤ f 0 * f 1 := by
  by_contra hneg; push Not at hneg
  have hne0 : f 0 ≠ 0 := fun h ↦ by simp [h] at hneg
  have hne1 : f 1 ≠ 0 := fun h ↦ by simp [h] at hneg
  have hρ0_sq : (ρ 0) ^ 2 < R ^ 2 := by
    have := hid 0 ⟨le_rfl, zero_le_one⟩; nlinarith [sq_pos_of_ne_zero hne0]
  have hρ1_sq : (ρ 1) ^ 2 < R ^ 2 := by
    have := hid 1 ⟨zero_le_one, le_rfl⟩; nlinarith [sq_pos_of_ne_zero hne1]
  have hρ0_gt : -R < ρ 0 := by nlinarith
  have hρ1_lt : ρ 1 < R := by nlinarith
  have hzero : ∃ t ∈ Icc (0 : ℝ) 1, f t = 0 := by
    rcases lt_or_gt_of_ne hne0 with hlt0 | hgt0
    · exact intermediate_value_Icc zero_le_one hf_cont ⟨hlt0.le, by nlinarith⟩
    · exact intermediate_value_Icc' zero_le_one hf_cont ⟨by nlinarith, hgt0.le⟩
  obtain ⟨t, ht, htz⟩ := hzero
  have hρt_sq : (ρ t) ^ 2 = R ^ 2 := by
    have := hid t ht; rw [htz, zero_pow two_ne_zero, add_zero] at this; nlinarith
  have h0t : ρ 0 ≤ ρ t := hρ_mono ⟨le_rfl, zero_le_one⟩ ht ht.1
  have ht1 : ρ t ≤ ρ 1 := hρ_mono ht ⟨zero_le_one, le_rfl⟩ ht.2
  nlinarith

private lemma nonparallel_decomp {d : ℕ} {eA eB : EuclideanSpace ℝ (Fin d)}
    (heA : ‖eA‖ = 1) (heB : ‖eB‖ = 1) (hc_abs : |⟪eA, eB⟫| < 1)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ (v_perp : EuclideanSpace ℝ (Fin d)) (s₀ r₀ : ℝ),
      ⟪eA, v_perp⟫ = 0 ∧ ⟪eB, v_perp⟫ = 0 ∧ u₀ = v_perp + (r₀ • eB - s₀ • eA) := by
  let c : ℝ := ⟪eA, eB⟫
  have hc_mem : -1 < c ∧ c < 1 := abs_lt.mp hc_abs
  have h1mc2 : 0 < 1 - c ^ 2 := by nlinarith [hc_mem.1, hc_mem.2]
  let s_α : ℝ := √(1 - c ^ 2)
  have hsα_pos : 0 < s_α := Real.sqrt_pos.mpr h1mc2
  let e₂ : EuclideanSpace ℝ (Fin d) := s_α⁻¹ • (eB - c • eA)
  have heA_e₂ : ⟪eA, e₂⟫ = 0 := by
    dsimp only [e₂]; rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, heA]; change s_α⁻¹ * (c - c * 1 ^ 2) = 0; ring
  have he₂_norm : ‖e₂‖ = 1 := by
    have hsq : ‖eB - c • eA‖ ^ 2 = 1 - c ^ 2 := by
      rw [norm_sub_sq_real, heB, real_inner_smul_right, real_inner_comm eA eB,
        norm_smul c eA, Real.norm_eq_abs, heA, mul_one, sq_abs]
      change 1 ^ 2 - 2 * (c * c) + c ^ 2 = 1 - c ^ 2; ring
    have hn : ‖eB - c • eA‖ = s_α := by rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    dsimp only [e₂]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsα_pos.le), hn, inv_mul_cancel₀ hsα_pos.ne']
  have heB_eq : eB = c • eA + s_α • e₂ := by
    dsimp only [e₂]; rw [smul_smul, mul_inv_cancel₀ hsα_pos.ne', one_smul]; abel
  let p₁ : ℝ := ⟪u₀, eA⟫
  let p₂ : ℝ := ⟪u₀, e₂⟫
  let v_perp : EuclideanSpace ℝ (Fin d) := u₀ - p₁ • eA - p₂ • e₂
  have hv_eA : ⟪eA, v_perp⟫ = 0 := by
    dsimp only [v_perp]; rw [inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, heA, heA_e₂, real_inner_comm u₀ eA]
    change p₁ - p₁ * 1 ^ 2 - p₂ * 0 = 0; ring
  have hv_e₂ : ⟪e₂, v_perp⟫ = 0 := by
    dsimp only [v_perp]; rw [inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, he₂_norm, real_inner_comm eA e₂,
      heA_e₂, real_inner_comm u₀ e₂]; change p₂ - p₁ * 0 - p₂ * 1 ^ 2 = 0; ring
  have hv_eB : ⟪eB, v_perp⟫ = 0 := by
    rw [heB_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left, hv_eA, hv_e₂]; ring
  let r₀ : ℝ := p₂ / s_α
  let s₀ : ℝ := c * r₀ - p₁
  refine ⟨v_perp, s₀, r₀, hv_eA, hv_eB, ?_⟩
  have hcomb : r₀ • eB - s₀ • eA = p₁ • eA + p₂ • e₂ := by
    rw [heB_eq, smul_add, smul_smul, smul_smul, div_mul_cancel₀ p₂ hsα_pos.ne']
    dsimp only [s₀]; module
  rw [hcomb]; dsimp only [v_perp]; module

private lemma monotoneOn_cos_affine_sector {ψ₀ ψ₁ : ℝ}
    (h : (ψ₀ ∈ Icc 0 Real.pi ∧ ψ₁ ∈ Icc 0 Real.pi ∧ ψ₁ ≤ ψ₀) ∨
         (ψ₀ ∈ Icc Real.pi (2 * Real.pi) ∧ ψ₁ ∈ Icc Real.pi (2 * Real.pi) ∧ ψ₀ ≤ ψ₁)) :
    MonotoneOn (fun t : ℝ ↦ Real.cos ((1 - t) * ψ₀ + t * ψ₁)) (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rcases h with ⟨h0, h1, hle⟩ | ⟨h0, h1, hle⟩
  · exact Real.antitoneOn_cos
      ⟨by nlinarith [hy.1, hy.2, h0.1, h1.1], by nlinarith [hy.1, hy.2, h0.2, h1.2]⟩
      ⟨by nlinarith [hx.1, hx.2, h0.1, h1.1], by nlinarith [hx.1, hx.2, h0.2, h1.2]⟩
      (by nlinarith)
  · exact strictMonoOn_cos_pi_two_pi.monotoneOn
      ⟨by nlinarith [hx.1, hx.2, h0.1, h1.1], by nlinarith [hx.1, hx.2, h0.2, h1.2]⟩
      ⟨by nlinarith [hy.1, hy.2, h0.1, h1.1], by nlinarith [hy.1, hy.2, h0.2, h1.2]⟩
      (by nlinarith)

private lemma nonparallel_identities {d : ℕ}
    {eA eB v_perp : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (heA : ‖eA‖ = 1) (heB : ‖eB‖ = 1) (hc : ⟪eA, eB⟫ = c)
    (hvA : ⟪eA, v_perp⟫ = 0) (hvB : ⟪eB, v_perp⟫ = 0) (s r : ℝ) :
    ⟪eA, v_perp + (r • eB - s • eA)⟫ = c * r - s ∧
    ⟪eB, v_perp + (r • eB - s • eA)⟫ = r - c * s ∧
    (1 - c ^ 2) * r ^ 2 + ⟪eA, v_perp + (r • eB - s • eA)⟫ ^ 2 =
      ‖v_perp + (r • eB - s • eA)‖ ^ 2 - ‖v_perp‖ ^ 2 ∧
    (1 - c ^ 2) * s ^ 2 + ⟪eB, v_perp + (r • eB - s • eA)⟫ ^ 2 =
      ‖v_perp + (r • eB - s • eA)‖ ^ 2 - ‖v_perp‖ ^ 2 := by
  have h1 : ⟪eA, v_perp + (r • eB - s • eA)⟫ = c * r - s := by
    rw [inner_add_right, hvA, zero_add, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, hc, real_inner_self_eq_norm_sq, heA]; ring
  have h2 : ⟪eB, v_perp + (r • eB - s • eA)⟫ = r - c * s := by
    rw [inner_add_right, hvB, zero_add, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, heB, real_inner_comm eA eB, hc]; ring
  have hnorm : ‖v_perp + (r • eB - s • eA)‖ ^ 2 =
      ‖v_perp‖ ^ 2 + (r ^ 2 - 2 * c * r * s + s ^ 2) := by
    have horth : ⟪v_perp, r • eB - s • eA⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm eB v_perp, hvB, real_inner_comm eA v_perp, hvA]; ring
    have hcomb : ‖r • eB - s • eA‖ ^ 2 = r ^ 2 - 2 * c * r * s + s ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        heB, heA, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left,
        real_inner_smul_right, real_inner_comm eA eB, hc]; ring
    rw [norm_add_sq_real, horth, mul_zero, add_zero, hcomb]
  exact ⟨h1, h2, by rw [h1, hnorm]; ring, by rw [h2, hnorm]; ring⟩

private lemma case_nonparallel_mp {d : ℕ}
    {A₀ B₀ A₁ B₁ eA eB v_perp : EuclideanSpace ℝ (Fin d)} {a b c s₀ r₀ R : ℝ}
    (ha : 0 < a) (hb : 0 < b) (heA : ‖eA‖ = 1) (heB : ‖eB‖ = 1)
    (hAeA : A₁ - A₀ = a • eA) (hBeB : B₁ - B₀ = b • eB)
    (hc : ⟪eA, eB⟫ = c) (h1mc2 : 0 < 1 - c ^ 2)
    (hR : 0 < R) (hR_mul : (1 - c ^ 2) * R ^ 2 = 1 - ‖v_perp‖ ^ 2)
    (hvA : ⟪eA, v_perp⟫ = 0) (hvB : ⟪eB, v_perp⟫ = 0)
    (hu₀ : B₀ - A₀ = v_perp + (r₀ • eB - s₀ • eA))
    (M : SegmentMotion A₀ B₀ A₁ B₁) (hM : M.totalLength = ‖A₁ - A₀‖ + ‖B₁ - B₀‖) :
    0 ≤ ⟪eA, B₀ - A₀⟫ * ⟪eA, B₁ - A₁⟫ ∧ 0 ≤ ⟪eB, B₀ - A₀⟫ * ⟪eB, B₁ - A₁⟫ := by
  have ha_eq : ‖A₁ - A₀‖ = a := by rw [hAeA, norm_smul, Real.norm_of_nonneg ha.le, heA, mul_one]
  have hb_eq : ‖B₁ - B₀‖ = b := by rw [hBeB, norm_smul, Real.norm_of_nonneg hb.le, heB, mul_one]
  have hAne : A₁ ≠ A₀ := fun h ↦ by rw [h, sub_self, norm_zero] at ha_eq; linarith
  have hBne : B₁ ≠ B₀ := fun h ↦ by rw [h, sub_self, norm_zero] at hb_eq; linarith
  obtain ⟨hLA, hLB⟩ := motion_eq_endpoints_eq_totalLength M hM
  obtain ⟨αA, _, hαAmono, _, _, hαAline⟩ := motion_monotone_A M hAne hLA
  obtain ⟨βB, _, hβBmono, _, _, hβBline⟩ := motion_monotone_A M.swap hBne hLB
  have heA_eq : ‖A₁ - A₀‖⁻¹ • (A₁ - A₀) = eA := by
    rw [ha_eq, hAeA, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  have heB_eq : ‖B₁ - B₀‖⁻¹ • (B₁ - B₀) = eB := by
    rw [hb_eq, hBeB, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
  let sf : ℝ → ℝ := fun t ↦ s₀ + αA t
  let rf : ℝ → ℝ := fun t ↦ r₀ + βB t
  have hdir_u : ∀ t ∈ Icc (0 : ℝ) 1, M.dirVec t = v_perp + (rf t • eB - sf t • eA) := fun t ht ↦ by
    have hAt : M.A t = A₀ + αA t • eA := by rw [← heA_eq]; exact hαAline t ht
    have hBt : M.B t = B₀ + βB t • eB := by rw [← heB_eq]; exact hβBline t ht
    rw [SegmentMotion.dirVec_apply, hAt, hBt]
    have h1 : (B₀ + βB t • eB) - (A₀ + αA t • eA) = (B₀ - A₀) + βB t • eB - αA t • eA := by module
    rw [h1, hu₀]; dsimp only [sf, rf]; module
  constructor
  · have h := nonparallel_sign_of_monotone_radius h1mc2 hR hR_mul
      (f := fun t ↦ ⟪eA, M.dirVec t⟫) (ρ := rf)
      (continuousOn_const.inner M.continuousOn_dirVec)
      (fun x hx y hy hxy ↦ by dsimp only [rf]; linarith [hβBmono hx hy hxy])
      (fun t ht ↦ by
        have hid := (nonparallel_identities heA heB hc hvA hvB (sf t) (rf t)).2.2.1
        rwa [← hdir_u t ht, M.norm_dirVec ht, one_pow] at hid)
    rwa [M.dirVec_zero, M.dirVec_one] at h
  · have h := nonparallel_sign_of_monotone_radius h1mc2 hR hR_mul
      (f := fun t ↦ ⟪eB, M.dirVec t⟫) (ρ := sf)
      (continuousOn_const.inner M.continuousOn_dirVec)
      (fun x hx y hy hxy ↦ by dsimp only [sf]; linarith [hαAmono hx hy hxy])
      (fun t ht ↦ by
        have hid := (nonparallel_identities heA heB hc hvA hvB (sf t) (rf t)).2.2.2
        rwa [← hdir_u t ht, M.norm_dirVec ht, one_pow] at hid)
    rwa [M.dirVec_zero, M.dirVec_one] at h

private lemma nonparallel_arc_unit_dist {d : ℕ}
    {A₀ B₀ eA eB v_perp : EuclideanSpace ℝ (Fin d)}
    {c s₀ r₀ R α s_α φ : ℝ}
    (heA : ‖eA‖ = 1) (heB : ‖eB‖ = 1) (hc : ⟪eA, eB⟫ = c)
    (hsα_sq : s_α ^ 2 = 1 - c ^ 2) (hcos_α : Real.cos α = c) (hsin_α : Real.sin α = s_α)
    (hR_mul : (1 - c ^ 2) * R ^ 2 = 1 - ‖v_perp‖ ^ 2)
    (hvA : ⟪eA, v_perp⟫ = 0) (hvB : ⟪eB, v_perp⟫ = 0)
    (hu₀ : B₀ - A₀ = v_perp + (r₀ • eB - s₀ • eA)) :
    ‖(B₀ + (R * Real.cos (φ - α) - r₀) • eB) - (A₀ + (R * Real.cos φ - s₀) • eA)‖ = 1 := by
  set s : ℝ := R * Real.cos φ
  set r : ℝ := R * Real.cos (φ - α)
  have hpos : (B₀ + (r - r₀) • eB) - (A₀ + (s - s₀) • eA) = v_perp + (r • eB - s • eA) := by
    have h1 : (B₀ + (r - r₀) • eB) - (A₀ + (s - s₀) • eA) =
        (B₀ - A₀) + (r - r₀) • eB - (s - s₀) • eA := by module
    rw [h1, hu₀]; module
  rw [hpos]
  have hidt := nonparallel_identities heA heB hc hvA hvB s r
  have hrc : r - c * s = R * s_α * Real.sin φ := by
    dsimp only [s, r]; rw [Real.cos_sub, hcos_α, hsin_α]; ring
  have htrig : (1 - c ^ 2) * s ^ 2 + (R * s_α * Real.sin φ) ^ 2 = (1 - c ^ 2) * R ^ 2 := by
    calc (1 - c ^ 2) * s ^ 2 + (R * s_α * Real.sin φ) ^ 2
        = (1 - c ^ 2) * R ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by
          dsimp only [s]; rw [← hsα_sq]; ring
      _ = (1 - c ^ 2) * R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hsq : ‖v_perp + (r • eB - s • eA)‖ ^ 2 = 1 := by
    have := hidt.2.2.2; rw [hidt.2.1, hrc] at this; linarith
  nlinarith [norm_nonneg (v_perp + (r • eB - s • eA))]

private lemma nonparallel_arc_motion {d : ℕ}
    {A₀ B₀ A₁ B₁ eA eB v_perp : EuclideanSpace ℝ (Fin d)}
    {a b c s₀ r₀ R α s_α ψ₀ ψ₁ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (heA : ‖eA‖ = 1) (heB : ‖eB‖ = 1)
    (hAeA : A₁ - A₀ = a • eA) (hBeB : B₁ - B₀ = b • eB)
    (hc : ⟪eA, eB⟫ = c) (hsα_sq : s_α ^ 2 = 1 - c ^ 2)
    (hcos_α : Real.cos α = c) (hsin_α : Real.sin α = s_α)
    (hR : 0 < R) (hR_mul : (1 - c ^ 2) * R ^ 2 = 1 - ‖v_perp‖ ^ 2)
    (hvA : ⟪eA, v_perp⟫ = 0) (hvB : ⟪eB, v_perp⟫ = 0)
    (hu₀ : B₀ - A₀ = v_perp + (r₀ • eB - s₀ • eA))
    (hψ₀c : R * Real.cos ψ₀ = s₀) (hψ₀cα : R * Real.cos (ψ₀ - α) = r₀)
    (hψ₁c : R * Real.cos ψ₁ = s₀ + a) (hψ₁cα : R * Real.cos (ψ₁ - α) = r₀ + b)
    (hα_pos : 0 < α)
    (hsector : (ψ₀ ∈ Icc α Real.pi ∧ ψ₁ ∈ Icc α Real.pi ∧ ψ₁ < ψ₀) ∨
               (ψ₀ ∈ Icc (Real.pi + α) (2 * Real.pi) ∧
                ψ₁ ∈ Icc (Real.pi + α) (2 * Real.pi) ∧ ψ₀ < ψ₁)) :
    ∃ M : SegmentMotion A₀ B₀ A₁ B₁, M.totalLength = ‖A₁ - A₀‖ + ‖B₁ - B₀‖ := by
  let φt : ℝ → ℝ := fun t ↦ (1 - t) * ψ₀ + t * ψ₁
  let αA : ℝ → ℝ := fun t ↦ R * Real.cos (φt t) - s₀
  let βB : ℝ → ℝ := fun t ↦ R * Real.cos (φt t - α) - r₀
  have hαA0 : αA 0 = 0 := by simp [αA, φt, hψ₀c]
  have hαA1 : αA 1 = a := by simp [αA, φt, hψ₁c]
  have hβB0 : βB 0 = 0 := by simp [βB, φt, hψ₀cα]
  have hβB1 : βB 1 = b := by simp [βB, φt, hψ₁cα]
  have hunit : ∀ t : ℝ, ‖(B₀ + βB t • eB) - (A₀ + αA t • eA)‖ = 1 := fun t ↦
    nonparallel_arc_unit_dist heA heB hc hsα_sq hcos_α hsin_α hR_mul hvA hvB hu₀
  have hmonoA : MonotoneOn αA (Icc (0 : ℝ) 1) := by
    have hsecA : (ψ₀ ∈ Icc 0 Real.pi ∧ ψ₁ ∈ Icc 0 Real.pi ∧ ψ₁ ≤ ψ₀) ∨
        (ψ₀ ∈ Icc Real.pi (2 * Real.pi) ∧ ψ₁ ∈ Icc Real.pi (2 * Real.pi) ∧ ψ₀ ≤ ψ₁) :=
      hsector.imp
        (fun ⟨h0, h1, hlt⟩ ↦ ⟨⟨le_trans hα_pos.le h0.1, h0.2⟩,
          ⟨le_trans hα_pos.le h1.1, h1.2⟩, hlt.le⟩)
        (fun ⟨h0, h1, hlt⟩ ↦ ⟨⟨by linarith only [hα_pos, h0.1], h0.2⟩,
          ⟨by linarith only [hα_pos, h1.1], h1.2⟩, hlt.le⟩)
    have hm := monotoneOn_cos_affine_sector hsecA
    intro x hx y hy hxy
    dsimp only [αA, φt]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (hm hx hy hxy) hR.le) s₀
  have hmonoB : MonotoneOn βB (Icc (0 : ℝ) 1) := by
    have hsecB : (ψ₀ - α ∈ Icc 0 Real.pi ∧ ψ₁ - α ∈ Icc 0 Real.pi ∧ ψ₁ - α ≤ ψ₀ - α) ∨
        (ψ₀ - α ∈ Icc Real.pi (2 * Real.pi) ∧
          ψ₁ - α ∈ Icc Real.pi (2 * Real.pi) ∧ ψ₀ - α ≤ ψ₁ - α) :=
      hsector.imp
        (fun ⟨h0, h1, hlt⟩ ↦ ⟨⟨sub_nonneg.mpr h0.1, by linarith only [hα_pos, h0.2]⟩,
          ⟨sub_nonneg.mpr h1.1, by linarith only [hα_pos, h1.2]⟩, sub_le_sub_right hlt.le α⟩)
        (fun ⟨h0, h1, hlt⟩ ↦ ⟨⟨by linarith only [h0.1], by linarith only [hα_pos, h0.2]⟩,
          ⟨by linarith only [h1.1], by linarith only [hα_pos, h1.2]⟩, sub_le_sub_right hlt.le α⟩)
    have hm := monotoneOn_cos_affine_sector hsecB
    intro x hx y hy hxy
    have harg : ∀ t : ℝ, φt t - α = (1 - t) * (ψ₀ - α) + t * (ψ₁ - α) := fun t ↦ by
      dsimp only [φt]; ring
    dsimp only [βB]; rw [harg x, harg y]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (hm hx hy hxy) hR.le) r₀
  have hlip_line : ∀ (P e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1) (δ c₀ : ℝ),
      ∃ K : ℝ≥0, LipschitzOnWith K
        (fun t : ℝ ↦ P + (R * Real.cos (φt t - δ) - c₀) • e) (Icc (0 : ℝ) 1) := by
    intro P e he δ c₀
    obtain ⟨K, hK⟩ := lipschitzOnWith_cos_affine R ψ₀ ψ₁ δ hR.le
    refine ⟨K, fun x hx y hy ↦ ?_⟩
    have hxy := hK hx hy
    rw [edist_dist, dist_eq_norm]; rw [edist_dist, Real.dist_eq] at hxy
    have hd : (P + (R * Real.cos (φt x - δ) - c₀) • e) -
        (P + (R * Real.cos (φt y - δ) - c₀) • e) =
        (R * Real.cos ((1 - x) * ψ₀ + x * ψ₁ - δ) -
         R * Real.cos ((1 - y) * ψ₀ + y * ψ₁ - δ)) • e := by simp only [φt]; module
    rw [hd, norm_smul, Real.norm_eq_abs, he, mul_one]; exact hxy
  have hlipA : ∃ K : ℝ≥0, LipschitzOnWith K (fun t ↦ A₀ + αA t • eA) (Icc (0 : ℝ) 1) := by
    simpa [αA] using hlip_line A₀ eA heA 0 s₀
  have hlipB : ∃ K : ℝ≥0, LipschitzOnWith K (fun t ↦ B₀ + βB t • eB) (Icc (0 : ℝ) 1) :=
    hlip_line B₀ eB heB α r₀
  refine ⟨{
    A := fun t ↦ A₀ + αA t • eA, B := fun t ↦ B₀ + βB t • eB
    A_zero := by simp [hαA0], A_one := by simp [hαA1, ← hAeA]
    B_zero := by simp [hβB0], B_one := by simp [hβB1, ← hBeB]
    unit_dist := fun t _ ↦ hunit t
    lipschitz_A := hlipA, lipschitz_B := hlipB
  }, ?_⟩
  have ha_eq : ‖A₁ - A₀‖ = a := by rw [hAeA, norm_smul, Real.norm_of_nonneg ha.le, heA, mul_one]
  have hb_eq : ‖B₁ - B₀‖ = b := by rw [hBeB, norm_smul, Real.norm_of_nonneg hb.le, heB, mul_one]
  rw [SegmentMotion.totalLength_def, ha_eq, hb_eq,
    trajectoryLength_of_monotone_line A₀ eA heA αA hmonoA hlipA,
    trajectoryLength_of_monotone_line B₀ eB heB βB hmonoB hlipB,
    hαA0, hαA1, hβB0, hβB1, sub_zero, sub_zero]

private lemma case_nonparallel_mpr {d : ℕ}
    {A₀ B₀ A₁ B₁ eA eB v_perp : EuclideanSpace ℝ (Fin d)} {a b c s₀ r₀ R : ℝ}
    (h₀ : IsUnitSegment A₀ B₀) (h₁ : IsUnitSegment A₁ B₁)
    (ha : 0 < a) (hb : 0 < b) (heA : ‖eA‖ = 1) (heB : ‖eB‖ = 1)
    (hAeA : A₁ - A₀ = a • eA) (hBeB : B₁ - B₀ = b • eB)
    (hc : ⟪eA, eB⟫ = c) (hc_mem : -1 < c ∧ c < 1)
    (hR : 0 < R) (hR_mul : (1 - c ^ 2) * R ^ 2 = 1 - ‖v_perp‖ ^ 2)
    (hvA : ⟪eA, v_perp⟫ = 0) (hvB : ⟪eB, v_perp⟫ = 0)
    (hu₀ : B₀ - A₀ = v_perp + (r₀ • eB - s₀ • eA))
    (hu₁ : B₁ - A₁ = v_perp + ((r₀ + b) • eB - (s₀ + a) • eA))
    (hA_nn : 0 ≤ ⟪eA, B₀ - A₀⟫ * ⟪eA, B₁ - A₁⟫)
    (hB_nn : 0 ≤ ⟪eB, B₀ - A₀⟫ * ⟪eB, B₁ - A₁⟫) :
    ∃ M : SegmentMotion A₀ B₀ A₁ B₁, M.totalLength = ‖A₁ - A₀‖ + ‖B₁ - B₀‖ := by
  have h1mc2 : 0 < 1 - c ^ 2 := by nlinarith [hc_mem.1, hc_mem.2]
  let α : ℝ := Real.arccos c
  let s_α : ℝ := √(1 - c ^ 2)
  have hsα_pos : 0 < s_α := Real.sqrt_pos.mpr h1mc2
  have hsα_sq : s_α ^ 2 = 1 - c ^ 2 := Real.sq_sqrt h1mc2.le
  have hα_pos : 0 < α := by
    have := Real.arccos_lt_arccos hc_mem.1.le hc_mem.2 le_rfl; rwa [Real.arccos_one] at this
  have hα_lt_π : α < Real.pi := by
    have := Real.arccos_lt_arccos le_rfl hc_mem.1 hc_mem.2.le; rwa [Real.arccos_neg_one] at this
  have hcos_α : Real.cos α = c := Real.cos_arccos hc_mem.1.le hc_mem.2.le
  have hsin_α : Real.sin α = s_α := Real.sin_arccos c
  have hid0 := nonparallel_identities heA heB hc hvA hvB s₀ r₀
  have hid1 := nonparallel_identities heA heB hc hvA hvB (s₀ + a) (r₀ + b)
  have hcirc0 : (1 - c ^ 2) * s₀ ^ 2 + (r₀ - c * s₀) ^ 2 = (1 - c ^ 2) * R ^ 2 := by
    have h := hid0.2.2.2; rw [hid0.2.1, ← hu₀, h₀.norm_sub, one_pow] at h; linarith
  have hcirc1 : (1 - c ^ 2) * (s₀ + a) ^ 2 + ((r₀ + b) - c * (s₀ + a)) ^ 2 =
      (1 - c ^ 2) * R ^ 2 := by
    have h := hid1.2.2.2; rw [hid1.2.1, ← hu₁, h₁.norm_sub, one_pow] at h; linarith
  obtain ⟨φ₀, hφ₀_mem, hcos0, hcosα0, hsin0, hsinα0⟩ :=
    unit_circle_lift hR hsα_pos hsα_sq hcos_α hsin_α hcirc0
  obtain ⟨φ₁, hφ₁_mem, hcos1, hcosα1, hsin1, hsinα1⟩ :=
    unit_circle_lift hR hsα_pos hsα_sq hcos_α hsin_α hcirc1
  have hRsα_pos : 0 < R * s_α := mul_pos hR hsα_pos
  have hsin_nn : 0 ≤ Real.sin φ₀ * Real.sin φ₁ := by
    have hmul : (R * s_α) ^ 2 * (Real.sin φ₀ * Real.sin φ₁) = ⟪eB, B₀ - A₀⟫ * ⟪eB, B₁ - A₁⟫ := by
      rw [hu₀, hu₁, hid0.2.1, hid1.2.1, ← hsin0, ← hsin1]; ring
    exact (mul_nonneg_iff_of_pos_left (sq_pos_of_pos hRsα_pos)).mp (hmul.symm ▸ hB_nn)
  have hsinα_nn : 0 ≤ Real.sin (φ₀ - α) * Real.sin (φ₁ - α) := by
    have hmul : (R * s_α) ^ 2 * (Real.sin (φ₀ - α) * Real.sin (φ₁ - α)) =
        ⟪eA, B₀ - A₀⟫ * ⟪eA, B₁ - A₁⟫ := by
      rw [hu₀, hu₁, hid0.1, hid1.1, ← hsinα0, ← hsinα1]; ring
    exact (mul_nonneg_iff_of_pos_left (sq_pos_of_pos hRsα_pos)).mp (hmul.symm ▸ hA_nn)
  obtain ⟨ψ₀, ψ₁, hψ₀c, hψ₀cα, hψ₁c, hψ₁cα, hsector⟩ := exists_monotone_circle_arc
    hα_pos hα_lt_π hφ₀_mem hφ₁_mem
    (lt_of_mul_lt_mul_left (by rw [hcos0, hcos1]; linarith) hR.le)
    (lt_of_mul_lt_mul_left (by rw [hcosα0, hcosα1]; linarith) hR.le)
    hsin_nn hsinα_nn
  exact nonparallel_arc_motion ha hb heA heB hAeA hBeB hc hsα_sq hcos_α hsin_α hR hR_mul
    hvA hvB hu₀ (by rw [hψ₀c, hcos0]) (by rw [hψ₀cα, hcosα0])
    (by rw [hψ₁c, hcos1]) (by rw [hψ₁cα, hcosα1]) hα_pos hsector

private lemma case_nonparallel_iff {d : ℕ}
    {A₀ B₀ A₁ B₁ eA eB : EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (h₀ : IsUnitSegment A₀ B₀) (h₁ : IsUnitSegment A₁ B₁)
    (ha : 0 < a) (hb : 0 < b) (heA : ‖eA‖ = 1) (heB : ‖eB‖ = 1)
    (hAeA : A₁ - A₀ = a • eA) (hBeB : B₁ - B₀ = b • eB) (hnonpar : |⟪eA, eB⟫| < 1) :
    (∃ M : SegmentMotion A₀ B₀ A₁ B₁, M.totalLength = ‖A₁ - A₀‖ + ‖B₁ - B₀‖) ↔
      0 ≤ ⟪A₁ - A₀, B₀ - A₀⟫ * ⟪A₁ - A₀, B₁ - A₁⟫ ∧
      0 ≤ ⟪B₁ - B₀, B₀ - A₀⟫ * ⟪B₁ - B₀, B₁ - A₁⟫ := by
  obtain ⟨v_perp, s₀, r₀, hvA, hvB, hu₀⟩ := nonparallel_decomp heA heB hnonpar (B₀ - A₀)
  let c : ℝ := ⟪eA, eB⟫
  have hc_mem : -1 < c ∧ c < 1 := abs_lt.mp hnonpar
  have h1mc2 : 0 < 1 - c ^ 2 := by nlinarith [hc_mem.1, hc_mem.2]
  have hu₁ : B₁ - A₁ = v_perp + ((r₀ + b) • eB - (s₀ + a) • eA) := by
    have h1 : B₁ - A₁ = (B₀ - A₀) + (B₁ - B₀) - (A₁ - A₀) := by abel
    rw [h1, hu₀, hBeB, hAeA]; module
  have hh2_lt : ‖v_perp‖ ^ 2 < 1 := by
    have hid0 := (nonparallel_identities heA heB rfl hvA hvB s₀ r₀).2.2.2
    have hid1 := (nonparallel_identities heA heB rfl hvA hvB (s₀ + a) (r₀ + b)).2.2.2
    rw [← hu₀, h₀.norm_sub, one_pow] at hid0
    rw [← hu₁, h₁.norm_sub, one_pow] at hid1
    have hle : ‖v_perp‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg s₀, sq_nonneg ⟪eB, B₀ - A₀⟫]
    rcases eq_or_lt_of_le hle with h_eq | h_lt
    · exfalso
      have hm0 : (1 - c ^ 2) * s₀ ^ 2 = 0 := by nlinarith [sq_nonneg s₀, sq_nonneg ⟪eB, B₀ - A₀⟫]
      have hm1 : (1 - c ^ 2) * (s₀ + a) ^ 2 = 0 := by
        nlinarith [sq_nonneg (s₀ + a), sq_nonneg ⟪eB, B₁ - A₁⟫]
      have hs0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hm0).resolve_left h1mc2.ne')
      have hs1 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hm1).resolve_left h1mc2.ne')
      linarith
    · exact h_lt
  let R : ℝ := √((1 - ‖v_perp‖ ^ 2) / (1 - c ^ 2))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos (by linarith) h1mc2)
  have hR_mul : (1 - c ^ 2) * R ^ 2 = 1 - ‖v_perp‖ ^ 2 := by
    dsimp only [R]
    rw [Real.sq_sqrt (div_nonneg (by linarith) h1mc2.le), mul_div_cancel₀ _ h1mc2.ne']
  have hsignA : 0 ≤ ⟪A₁ - A₀, B₀ - A₀⟫ * ⟪A₁ - A₀, B₁ - A₁⟫ ↔
      0 ≤ ⟪eA, B₀ - A₀⟫ * ⟪eA, B₁ - A₁⟫ := by
    rw [hAeA, real_inner_smul_left, real_inner_smul_left]
    have : a * ⟪eA, B₀ - A₀⟫ * (a * ⟪eA, B₁ - A₁⟫) = a ^ 2 * (⟪eA, B₀ - A₀⟫ * ⟪eA, B₁ - A₁⟫) := by
      ring
    rw [this]; exact mul_nonneg_iff_of_pos_left (sq_pos_of_pos ha)
  have hsignB : 0 ≤ ⟪B₁ - B₀, B₀ - A₀⟫ * ⟪B₁ - B₀, B₁ - A₁⟫ ↔
      0 ≤ ⟪eB, B₀ - A₀⟫ * ⟪eB, B₁ - A₁⟫ := by
    rw [hBeB, real_inner_smul_left, real_inner_smul_left]
    have : b * ⟪eB, B₀ - A₀⟫ * (b * ⟪eB, B₁ - A₁⟫) = b ^ 2 * (⟪eB, B₀ - A₀⟫ * ⟪eB, B₁ - A₁⟫) := by
      ring
    rw [this]; exact mul_nonneg_iff_of_pos_left (sq_pos_of_pos hb)
  rw [hsignA, hsignB]
  exact ⟨fun ⟨M, hM⟩ ↦ case_nonparallel_mp ha hb heA heB hAeA hBeB rfl h1mc2 hR_pos hR_mul
      hvA hvB hu₀ M hM,
    fun ⟨hA, hB⟩ ↦ case_nonparallel_mpr h₀ h₁ ha hb heA heB hAeA hBeB rfl hc_mem hR_pos hR_mul
      hvA hvB hu₀ hu₁ hA hB⟩

/-! ### Main Theorem -/

/-- Necessary and sufficient condition for two unit segments $A_0 B_0$ and $A_1 B_1$ in
$\mathbb{R}^d$ to admit a continuous rigid motion achieving the endpoint-displacement lower
bound $L(A_0 B_0, A_1 B_1) = \|A_1 - A_0\| + \|B_1 - B_0\|$. -/
theorem exists_motion_totalLength_eq_displacement_iff {d : ℕ}
    {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)}
    (h₀ : IsUnitSegment A₀ B₀) (h₁ : IsUnitSegment A₁ B₁) :
    (∃ M : SegmentMotion A₀ B₀ A₁ B₁, M.totalLength = ‖A₁ - A₀‖ + ‖B₁ - B₀‖) ↔
      0 ≤ ⟪A₁ - A₀, B₀ - A₀⟫ * ⟪A₁ - A₀, B₁ - A₁⟫ ∧
      0 ≤ ⟪B₁ - B₀, B₀ - A₀⟫ * ⟪B₁ - B₀, B₁ - A₁⟫ := by
  by_cases hA : A₁ = A₀
  · rcases hA with rfl
    by_cases hB : B₁ = B₀
    · rcases hB with rfl
      refine ⟨fun _ ↦ by simp, fun _ ↦ ?_⟩
      refine ⟨{
        A := fun _ ↦ A₁, B := fun _ ↦ B₁
        A_zero := rfl, A_one := rfl, B_zero := rfl, B_one := rfl
        unit_dist := fun _ _ ↦ h₀.norm_sub
        lipschitz_A := ⟨0, fun _ _ _ _ ↦ by simp⟩
        lipschitz_B := ⟨0, fun _ _ _ _ ↦ by simp⟩
      }, ?_⟩
      simp [SegmentMotion.totalLength_def, trajectoryLength_def, eVariationOn]
    · exact case_fixed_A h₀ h₁ hB
  · by_cases hB : B₁ = B₀
    · rcases hB with rfl
      have hswap := case_fixed_A h₀.symm h₁.symm hA
      have hLHS : (∃ M : SegmentMotion A₀ B₁ A₁ B₁, M.totalLength = ‖A₁ - A₀‖ + ‖B₁ - B₁‖) ↔
          (∃ M : SegmentMotion B₁ A₀ B₁ A₁, M.totalLength = ‖B₁ - B₁‖ + ‖A₁ - A₀‖) :=
        ⟨fun ⟨M, hM⟩ ↦ ⟨M.swap, by rw [M.swap_totalLength, hM, add_comm]⟩,
         fun ⟨M, hM⟩ ↦ ⟨M.swap, by rw [M.swap_totalLength, hM, add_comm]⟩⟩
      have hRHS : (0 ≤ ⟪A₁ - A₀, B₁ - A₀⟫ * ⟪A₁ - A₀, B₁ - A₁⟫ ∧
            0 ≤ ⟪B₁ - B₁, B₁ - A₀⟫ * ⟪B₁ - B₁, B₁ - A₁⟫) ↔
          (0 ≤ ⟪B₁ - B₁, A₀ - B₁⟫ * ⟪B₁ - B₁, A₁ - B₁⟫ ∧
            0 ≤ ⟪A₁ - A₀, A₀ - B₁⟫ * ⟪A₁ - A₀, A₁ - B₁⟫) := by
        have hneg : ⟪A₁ - A₀, B₁ - A₀⟫ * ⟪A₁ - A₀, B₁ - A₁⟫ =
            ⟪A₁ - A₀, A₀ - B₁⟫ * ⟪A₁ - A₀, A₁ - B₁⟫ := by
          have h1 : B₁ - A₀ = -(A₀ - B₁) := by abel
          have h2 : B₁ - A₁ = -(A₁ - B₁) := by abel
          rw [h1, h2, inner_neg_right, inner_neg_right, neg_mul_neg]
        simp [hneg]
      rw [hLHS, hRHS]; exact hswap
    · have ha : 0 < ‖A₁ - A₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hA)
      have hb : 0 < ‖B₁ - B₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hB)
      have heA : ‖‖A₁ - A₀‖⁻¹ • (A₁ - A₀)‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), inv_mul_cancel₀ ha.ne']
      have heB : ‖‖B₁ - B₀‖⁻¹ • (B₁ - B₀)‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le), inv_mul_cancel₀ hb.ne']
      have hle : |⟪‖A₁ - A₀‖⁻¹ • (A₁ - A₀), ‖B₁ - B₀‖⁻¹ • (B₁ - B₀)⟫| ≤ 1 := by
        simpa [heA, heB] using abs_real_inner_le_norm
          (‖A₁ - A₀‖⁻¹ • (A₁ - A₀)) (‖B₁ - B₀‖⁻¹ • (B₁ - B₀))
      rcases eq_or_lt_of_le hle with hpar | hnonpar
      · exact case_parallel h₀ h₁ hA hB hpar
      · exact case_nonparallel_iff h₀ h₁ ha hb heA heB
          (by rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul])
          (by rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul]) hnonpar

end

end Papers.arxiv_2606_23268
