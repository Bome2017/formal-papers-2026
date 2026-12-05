
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Gatti, Giacomo Como, "On the dynamic
   behavior of the network SIRS epidemic model", arXiv:2604.21065,
   https://arxiv.org/abs/2604.21065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2604_21065.Defs
/-!
# Positivity of Solutions of the Network SIRS Model (`arXiv:2604.21065v1`, Section II & Appendix B)
Formalizes Proposition 1 (`\label{theo:system_pos}`, Section II, p. 2) and Appendix B
(`\label{app:lemma_positiveness}`, Lemma 6 `\label{lemma:positivness}`) of Gatti and Como
(`arXiv:2604.21065v1`): integrating-factor lower bounds, Equation (16) (`formula_derivazione_k`),
the `Fin 3` counterexample (`lemma_positiveness_arbitrary_node_counterexample`), the sharp
minimum-delay theorem (`lemma_positiveness`), and Proposition 1 (`theo_system_pos`).
-/

public section

namespace Papers.arxiv_2604_21065
open Filter Function Matrix Metric Real Set Topology
open scoped ContDiff Matrix NNReal Topology
noncomputable section
variable {V : Type*}
/-! ### 1. Componentwise Derivatives and Integrating-Factor Inequalities -/
private def projXL (i : V) : SIRSState V →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (V → ℝ) ((V → ℝ) × (V → ℝ)))
private def projYL (i : V) : SIRSState V →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).comp
    ((ContinuousLinearMap.fst ℝ (V → ℝ) (V → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (V → ℝ) ((V → ℝ) × (V → ℝ))))
private def projZL (i : V) : SIRSState V →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).comp
    ((ContinuousLinearMap.snd ℝ (V → ℝ) (V → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (V → ℝ) ((V → ℝ) × (V → ℝ))))
theorem hasDerivWithinAt_x_of_isSIRSSolution [Fintype V] {W : Matrix V V ℝ} {γ δ : V → ℝ}
    {p : ℝ → SIRSState V} (hp : IsSIRSSolution W γ δ p) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) (i : V) :
    HasDerivWithinAt (fun s ↦ (p s).1 i)
      (-(W *ᵥ (p t).2.1) i * (p t).1 i + δ i * (p t).2.2 i) (Ici 0) t := by
  rw [← sirsVectorField_fst W γ δ (p t) i]
  exact (projXL i).hasFDerivAt.comp_hasDerivWithinAt t (isSIRSSolution_iff.mp hp t ht)
theorem hasDerivWithinAt_y_of_isSIRSSolution [Fintype V] {W : Matrix V V ℝ} {γ δ : V → ℝ}
    {p : ℝ → SIRSState V} (hp : IsSIRSSolution W γ δ p) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) (i : V) :
    HasDerivWithinAt (fun s ↦ (p s).2.1 i)
      ((W *ᵥ (p t).2.1) i * (p t).1 i - γ i * (p t).2.1 i) (Ici 0) t := by
  rw [← sirsVectorField_snd_fst W γ δ (p t) i]
  exact (projYL i).hasFDerivAt.comp_hasDerivWithinAt t (isSIRSSolution_iff.mp hp t ht)
theorem hasDerivWithinAt_z_of_isSIRSSolution [Fintype V] {W : Matrix V V ℝ} {γ δ : V → ℝ}
    {p : ℝ → SIRSState V} (hp : IsSIRSSolution W γ δ p) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) (i : V) :
    HasDerivWithinAt (fun s ↦ (p s).2.2 i) (γ i * (p t).2.1 i - δ i * (p t).2.2 i) (Ici 0) t := by
  rw [← sirsVectorField_snd_snd W γ δ (p t) i]
  exact (projZL i).hasFDerivAt.comp_hasDerivWithinAt t (isSIRSSolution_iff.mp hp t ht)
private theorem hasDerivWithinAt_exp_mul {f f' : ℝ → ℝ} {c s t u : ℝ} (hs : 0 ≤ s)
    (hf : HasDerivWithinAt f (f' u) (Ici 0) u) :
    HasDerivWithinAt (fun r ↦ Real.exp (c * r) * f r)
      (Real.exp (c * u) * (f' u + c * f u)) (Icc s t) u := by
  have hexp : HasDerivWithinAt (fun r ↦ Real.exp (c * r)) (Real.exp (c * u) * c) (Ici 0) u := by
    simpa using (((hasDerivAt_id u).const_mul c).exp).hasDerivWithinAt
  exact ((hexp.mul hf).mono fun _ (hr : _ ∈ Icc s t) ↦ hs.trans hr.1).congr_deriv (by ring)
private theorem ge_mul_exp_of_hasDerivWithinAt {f f' : ℝ → ℝ} {c s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (hf : ∀ u ∈ Icc s t, HasDerivWithinAt f (f' u) (Ici 0) u)
    (hge : ∀ u ∈ Ioo s t, 0 ≤ f' u + c * f u) : f s * Real.exp (-c * (t - s)) ≤ f t := by
  have hF := fun u (hu : u ∈ Icc s t) ↦ hasDerivWithinAt_exp_mul (c := c) (t := t) hs (hf u hu)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t)
    (fun u hu ↦ (hF u hu).continuousWithinAt)
    (fun u hu ↦ (hF u (interior_subset hu)).mono interior_subset)
    (fun u hu ↦ mul_nonneg (Real.exp_pos _).le (hge u (by simpa [interior_Icc] using hu)))
  have hle := mul_le_mul_of_nonneg_left (hmono ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst)
    (Real.exp_pos (-c * t)).le
  calc f s * Real.exp (-c * (t - s)) = Real.exp (-c * t) * (Real.exp (c * s) * f s) := by
          rw [mul_comm (f s), ← mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (-c * t) * (Real.exp (c * t) * f t) := hle
    _ = f t := by rw [← mul_assoc, ← Real.exp_add]; simp
private theorem gt_mul_exp_of_hasDerivWithinAt_pos {f f' : ℝ → ℝ} {c s t : ℝ} (hs : 0 ≤ s)
    (hst : s < t) (hf : ∀ u ∈ Icc s t, HasDerivWithinAt f (f' u) (Ici 0) u)
    (hgt : ∀ u ∈ Ioo s t, 0 < f' u + c * f u) : f s * Real.exp (-c * (t - s)) < f t := by
  have hF := fun u (hu : u ∈ Icc s t) ↦ hasDerivWithinAt_exp_mul (c := c) (t := t) hs (hf u hu)
  have hstrict := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc s t)
    (fun u hu ↦ (hF u hu).continuousWithinAt)
    (fun u hu ↦ (hF u (interior_subset hu)).mono interior_subset)
    (fun u hu ↦ mul_pos (Real.exp_pos _) (hgt u (by simpa [interior_Icc] using hu)))
  have hlt := mul_lt_mul_of_pos_left (hstrict ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst)
    (Real.exp_pos (-c * t))
  calc f s * Real.exp (-c * (t - s)) = Real.exp (-c * t) * (Real.exp (c * s) * f s) := by
          rw [mul_comm (f s), ← mul_assoc, ← Real.exp_add]; congr 2; ring
    _ < Real.exp (-c * t) * (Real.exp (c * t) * f t) := hlt
    _ = f t := by rw [← mul_assoc, ← Real.exp_add]; simp
/-- Exponential lower bound $y_i(t) \ge y_i(s) e^{-\gamma_i (t - s)}$ for $0 \le s \le t$. -/
theorem y_ge_mul_exp_of_isSIRSSolution [Fintype V] {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 ≤ γ i) (hδ : ∀ i, 0 ≤ δ i) {p : ℝ → SIRSState V}
    (hp0 : p 0 ∈ sirsStateSpace V) (hp : IsSIRSSolution W γ δ p) (i : V) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) : (p s).2.1 i * Real.exp (-γ i * (t - s)) ≤ (p t).2.1 i := by
  have hmem := mem_sirsStateSpace_of_isSIRSSolution hW hγ hδ hp0 hp
  refine ge_mul_exp_of_hasDerivWithinAt hs hst
    (fun u hu ↦ hasDerivWithinAt_y_of_isSIRSSolution hp (hs.trans hu.1) i) (fun u hu ↦ ?_)
  have hpu := mem_sirsStateSpace_iff.mp (hmem u (hs.trans hu.1.le))
  have hWy : 0 ≤ (W *ᵥ (p u).2.1) i :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW i j) (hpu.1 j).2.1
  linarith [mul_nonneg hWy (hpu.1 i).1]
/-- Once $y_i(s) > 0$ at some time $s \ge 0$, $y_i(t) > 0$ for all $t \ge s$. -/
theorem y_pos_of_pos_at_le [Fintype V] {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 ≤ γ i) (hδ : ∀ i, 0 ≤ δ i) {p : ℝ → SIRSState V}
    (hp0 : p 0 ∈ sirsStateSpace V) (hp : IsSIRSSolution W γ δ p) {i : V} {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (hys : 0 < (p s).2.1 i) : 0 < (p t).2.1 i :=
  lt_of_lt_of_le (mul_pos hys (Real.exp_pos _))
    (y_ge_mul_exp_of_isSIRSSolution hW hγ hδ hp0 hp i hs hst)
/-- Exponential lower bound $z_i(t) \ge z_i(s) e^{-\delta_i (t - s)}$ for $0 \le s \le t$. -/
theorem z_ge_mul_exp_of_isSIRSSolution [Fintype V] {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 ≤ γ i) (hδ : ∀ i, 0 ≤ δ i) {p : ℝ → SIRSState V}
    (hp0 : p 0 ∈ sirsStateSpace V) (hp : IsSIRSSolution W γ δ p) (i : V) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) : (p s).2.2 i * Real.exp (-δ i * (t - s)) ≤ (p t).2.2 i := by
  have hmem := mem_sirsStateSpace_of_isSIRSSolution hW hγ hδ hp0 hp
  refine ge_mul_exp_of_hasDerivWithinAt hs hst
    (fun u hu ↦ hasDerivWithinAt_z_of_isSIRSSolution hp (hs.trans hu.1) i) (fun u hu ↦ ?_)
  linarith [mul_nonneg (hγ i) ((mem_sirsStateSpace_iff.mp (hmem u (hs.trans hu.1.le))).1 i).2.1]
/-- Once $z_i(s) > 0$ at some time $s \ge 0$, $z_i(t) > 0$ for all $t \ge s$. -/
theorem z_pos_of_pos_at_le [Fintype V] {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 ≤ γ i) (hδ : ∀ i, 0 ≤ δ i) {p : ℝ → SIRSState V}
    (hp0 : p 0 ∈ sirsStateSpace V) (hp : IsSIRSSolution W γ δ p) {i : V} {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (hzs : 0 < (p s).2.2 i) : 0 < (p t).2.2 i :=
  lt_of_lt_of_le (mul_pos hzs (Real.exp_pos _))
    (z_ge_mul_exp_of_isSIRSSolution hW hγ hδ hp0 hp i hs hst)
/-- If $\gamma_i > 0$ and $y_i(u) > 0$ on $(s, t)$ with $0 \le s < t$, then $z_i(t) > 0$. -/
theorem z_pos_of_y_pos [Fintype V] {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 ≤ γ i) (hδ : ∀ i, 0 ≤ δ i) {p : ℝ → SIRSState V}
    (hp0 : p 0 ∈ sirsStateSpace V) (hp : IsSIRSSolution W γ δ p) {i : V} (hγi : 0 < γ i)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (hy : ∀ u ∈ Ioo s t, 0 < (p u).2.1 i) :
    0 < (p t).2.2 i := by
  have hmem := mem_sirsStateSpace_of_isSIRSSolution hW hγ hδ hp0 hp
  have hgt := gt_mul_exp_of_hasDerivWithinAt_pos (c := δ i) hs hst
    (fun u hu ↦ hasDerivWithinAt_z_of_isSIRSSolution hp (hs.trans hu.1) i)
    (fun u hu ↦ by linarith [mul_pos hγi (hy u hu)])
  exact lt_of_le_of_lt
    (mul_nonneg ((mem_sirsStateSpace_iff.mp (hmem s hs)).1 i).2.2 (Real.exp_pos _).le) hgt
/-- Exponential lower bound $x_i(t) \ge x_i(s) e^{-(\sum_j W_{ij})(t - s)}$ for $0 \le s \le t$. -/
theorem x_ge_mul_exp_of_isSIRSSolution [Fintype V] {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 ≤ γ i) (hδ : ∀ i, 0 ≤ δ i) {p : ℝ → SIRSState V}
    (hp0 : p 0 ∈ sirsStateSpace V) (hp : IsSIRSSolution W γ δ p) (i : V) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) : (p s).1 i * Real.exp (-(∑ j, W i j) * (t - s)) ≤ (p t).1 i := by
  have hmem := mem_sirsStateSpace_of_isSIRSSolution hW hγ hδ hp0 hp
  refine ge_mul_exp_of_hasDerivWithinAt hs hst
    (fun u hu ↦ hasDerivWithinAt_x_of_isSIRSSolution hp (hs.trans hu.1) i) (fun u hu ↦ ?_)
  have hpu := hmem u (hs.trans hu.1.le)
  have hpu_mem := mem_sirsStateSpace_iff.mp hpu
  have hWy_le : (W *ᵥ (p u).2.1) i ≤ ∑ j, W i j := Finset.sum_le_sum fun j _ ↦ by
    simpa using mul_le_mul_of_nonneg_left (mem_sirsStateSpace_le_one hpu j).2.1 (hW i j)
  linarith [mul_nonneg (sub_nonneg.mpr hWy_le) (hpu_mem.1 i).1,
    mul_nonneg (hδ i) (hpu_mem.1 i).2.2]
/-- Once $x_i(s) > 0$ at some time $s \ge 0$, $x_i(t) > 0$ for all $t \ge s$. -/
theorem x_pos_of_pos_at_le [Fintype V] {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 ≤ γ i) (hδ : ∀ i, 0 ≤ δ i) {p : ℝ → SIRSState V}
    (hp0 : p 0 ∈ sirsStateSpace V) (hp : IsSIRSSolution W γ δ p) {i : V} {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (hxs : 0 < (p s).1 i) : 0 < (p t).1 i :=
  lt_of_lt_of_le (mul_pos hxs (Real.exp_pos _))
    (x_ge_mul_exp_of_isSIRSSolution hW hγ hδ hp0 hp i hs hst)
/-- If $\delta_i > 0$ and $z_i(u) > 0$ on $(s, t)$ with $0 \le s < t$, then $x_i(t) > 0$. -/
theorem x_pos_of_z_pos [Fintype V] {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 ≤ γ i) (hδ : ∀ i, 0 ≤ δ i) {p : ℝ → SIRSState V}
    (hp0 : p 0 ∈ sirsStateSpace V) (hp : IsSIRSSolution W γ δ p) {i : V} (hδi : 0 < δ i)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (hz : ∀ u ∈ Ioo s t, 0 < (p u).2.2 i) :
    0 < (p t).1 i := by
  have hmem := mem_sirsStateSpace_of_isSIRSSolution hW hγ hδ hp0 hp
  have hgt := gt_mul_exp_of_hasDerivWithinAt_pos (c := ∑ j, W i j) hs hst
    (fun u hu ↦ hasDerivWithinAt_x_of_isSIRSSolution hp (hs.trans hu.1) i) fun u hu ↦ by
      have hpu := hmem u (hs.trans hu.1.le)
      have hpu_mem := mem_sirsStateSpace_iff.mp hpu
      have hWy_le : (W *ᵥ (p u).2.1) i ≤ ∑ j, W i j := Finset.sum_le_sum fun j _ ↦ by
        simpa using mul_le_mul_of_nonneg_left (mem_sirsStateSpace_le_one hpu j).2.1 (hW i j)
      linarith [mul_nonneg (sub_nonneg.mpr hWy_le) (hpu_mem.1 i).1, mul_pos hδi (hz u hu)]
  exact lt_of_le_of_lt
    (mul_nonneg ((mem_sirsStateSpace_iff.mp (hmem s hs)).1 i).1 (Real.exp_pos _).le) hgt
/-- For every initial state $p(0) \in \mathcal{X}$ and positive rates $\gamma_i > 0, \delta_i > 0$,
the susceptible fraction $x_i(t)$ is strictly positive for all $t > 0$. -/
theorem x_pos_of_isSIRSSolution [Fintype V] {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i) {p : ℝ → SIRSState V}
    (hp0 : p 0 ∈ sirsStateSpace V) (hp : IsSIRSSolution W γ δ p) (i : V) {t : ℝ} (ht : 0 < t) :
    0 < (p t).1 i := by
  have hγ0 : ∀ j, 0 ≤ γ j := fun j ↦ (hγ j).le
  have hδ0 : ∀ j, 0 ≤ δ j := fun j ↦ (hδ j).le
  have hp0_mem := mem_sirsStateSpace_iff.mp hp0
  obtain ⟨hx0, _, hz0⟩ := hp0_mem.1 i
  rcases hx0.lt_or_eq with hx_pos | hx_zero
  · exact x_pos_of_pos_at_le hW hγ0 hδ0 hp0 hp le_rfl ht.le hx_pos
  · rcases hz0.lt_or_eq with hz_pos | hz_zero
    · exact x_pos_of_z_pos hW hγ0 hδ0 hp0 hp (hδ i) le_rfl ht fun u hu ↦
        z_pos_of_pos_at_le hW hγ0 hδ0 hp0 hp le_rfl hu.1.le hz_pos
    · have hy_pos : 0 < (p 0).2.1 i := by linarith [hp0_mem.2 i]
      exact x_pos_of_z_pos hW hγ0 hδ0 hp0 hp (hδ i) le_rfl ht fun u hu ↦
        z_pos_of_y_pos hW hγ0 hδ0 hp0 hp (hγ i) le_rfl hu.1 fun r hr ↦
          y_pos_of_pos_at_le hW hγ0 hδ0 hp0 hp le_rfl hr.1.le hy_pos
/-- Infection propagation across a directed edge $(u, v)$ with $W_{uv} > 0$: if $y_v(r) > 0$ for
all $r \in (s, t)$ (with $0 \le s < t$), then $y_u(t) > 0$. -/
theorem y_pos_step_along_edge [Fintype V] {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i) {p : ℝ → SIRSState V}
    (hp0 : p 0 ∈ sirsStateSpace V) (hp : IsSIRSSolution W γ δ p) {u v : V} (hWuv : 0 < W u v)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (hyv : ∀ r ∈ Ioo s t, 0 < (p r).2.1 v) :
    0 < (p t).2.1 u := by
  have hγ0 : ∀ j, 0 ≤ γ j := fun j ↦ (hγ j).le
  have hδ0 : ∀ j, 0 ≤ δ j := fun j ↦ (hδ j).le
  have hmem := mem_sirsStateSpace_of_isSIRSSolution hW hγ0 hδ0 hp0 hp
  have hgt := gt_mul_exp_of_hasDerivWithinAt_pos (c := γ u) hs hst
    (fun r hr ↦ hasDerivWithinAt_y_of_isSIRSSolution hp (hs.trans hr.1) u) fun r hr ↦ by
      have hr_pos : 0 < r := lt_of_le_of_lt hs hr.1
      have hpr := mem_sirsStateSpace_iff.mp (hmem r hr_pos.le)
      have hxu : 0 < (p r).1 u := x_pos_of_isSIRSSolution hW hγ hδ hp0 hp u hr_pos
      have hWy : W u v * (p r).2.1 v ≤ (W *ᵥ (p r).2.1) u :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg (hW u j) (hpr.1 j).2.1) (Finset.mem_univ v)
      linarith [mul_pos (lt_of_lt_of_le (mul_pos hWuv (hyv r hr)) hWy) hxu]
  exact lt_of_le_of_lt
    (mul_nonneg ((mem_sirsStateSpace_iff.mp (hmem s hs)).1 u).2.1 (Real.exp_pos _).le) hgt
/-! ### 2. Higher-Order Derivatives, `Fin 3` Counterexample, and Lemma 6 (Appendix B) -/
/-- Recursive sequence of $k$-th time derivatives $(x^{(k)}, y^{(k)}, z^{(k)})$ along the network
SIRS vector field starting from state `p₀` (Appendix B, Equation (16)). -/
def sirsDerivSeq [Fintype V] (W : Matrix V V ℝ) (γ δ : V → ℝ) (p₀ : SIRSState V) :
    ℕ → SIRSState V
  | 0 => p₀
  | k + 1 =>
    let I : V → ℝ := fun i ↦ ∑ j : V, W i j * ∑ h : Fin (k + 1),
      (Nat.choose k h.1 : ℝ) * (sirsDerivSeq W γ δ p₀ h.1).2.1 j *
        (sirsDerivSeq W γ δ p₀ (k - h.1)).1 i
    (fun i ↦ -I i + δ i * (sirsDerivSeq W γ δ p₀ k).2.2 i,
     fun i ↦ I i - γ i * (sirsDerivSeq W γ δ p₀ k).2.1 i,
     fun i ↦ γ i * (sirsDerivSeq W γ δ p₀ k).2.1 i - δ i * (sirsDerivSeq W γ δ p₀ k).2.2 i)
@[simp]
theorem sirsDerivSeq_zero [Fintype V] (W : Matrix V V ℝ) (γ δ : V → ℝ) (p₀ : SIRSState V) :
    sirsDerivSeq W γ δ p₀ 0 = p₀ := by rw [sirsDerivSeq]
/-- **Equation (16) (`\label{formula_derivazione_k}`, Appendix B)**: Leibniz formula for the
$(k + 1)$-st derivative of $y_i$. -/
theorem formula_derivazione_k [Fintype V] (W : Matrix V V ℝ) (γ δ : V → ℝ) (p₀ : SIRSState V)
    (k : ℕ) (i : V) : (sirsDerivSeq W γ δ p₀ (k + 1)).2.1 i =
      (∑ j : V, W i j * ∑ h ∈ Finset.range (k + 1),
        (Nat.choose k h : ℝ) * (sirsDerivSeq W γ δ p₀ h).2.1 j *
          (sirsDerivSeq W γ δ p₀ (k - h)).1 i) - γ i * (sirsDerivSeq W γ δ p₀ k).2.1 i := by
  rw [sirsDerivSeq]
  refine congrArg (· - _) (Finset.sum_congr rfl fun j _ ↦ congrArg (W i j * ·) ?_)
  exact Fin.sum_univ_eq_sum_range (fun h ↦ (Nat.choose k h : ℝ) *
    (sirsDerivSeq W γ δ p₀ h).2.1 j * (sirsDerivSeq W γ δ p₀ (k - h)).1 i) (k + 1)
theorem sirsDerivSeq_succ_x [Fintype V] (W : Matrix V V ℝ) (γ δ : V → ℝ) (p₀ : SIRSState V)
    (k : ℕ) (i : V) : (sirsDerivSeq W γ δ p₀ (k + 1)).1 i =
      -(∑ j : V, W i j * ∑ h ∈ Finset.range (k + 1),
        (Nat.choose k h : ℝ) * (sirsDerivSeq W γ δ p₀ h).2.1 j *
          (sirsDerivSeq W γ δ p₀ (k - h)).1 i) + δ i * (sirsDerivSeq W γ δ p₀ k).2.2 i := by
  rw [sirsDerivSeq]
  refine congrArg (-· + _) (Finset.sum_congr rfl fun j _ ↦ congrArg (W i j * ·) ?_)
  exact Fin.sum_univ_eq_sum_range (fun h ↦ (Nat.choose k h : ℝ) *
    (sirsDerivSeq W γ δ p₀ h).2.1 j * (sirsDerivSeq W γ δ p₀ (k - h)).1 i) (k + 1)
theorem sirsDerivSeq_succ_z [Fintype V] (W : Matrix V V ℝ) (γ δ : V → ℝ) (p₀ : SIRSState V)
    (k : ℕ) (i : V) : (sirsDerivSeq W γ δ p₀ (k + 1)).2.2 i =
      γ i * (sirsDerivSeq W γ δ p₀ k).2.1 i - δ i * (sirsDerivSeq W γ δ p₀ k).2.2 i := by
  rw [sirsDerivSeq]
@[simp]
theorem sirsDerivSeq_one [Fintype V] (W : Matrix V V ℝ) (γ δ : V → ℝ) (p₀ : SIRSState V) :
    sirsDerivSeq W γ δ p₀ 1 = sirsVectorField W γ δ p₀ := by
  ext i
  · rw [sirsDerivSeq_succ_x, sirsVectorField_fst]
    simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  · rw [formula_derivazione_k, sirsVectorField_snd_fst]
    simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  · rw [sirsDerivSeq_succ_z, sirsVectorField_snd_snd]; simp
private theorem leibniz_binomial_sum_step (a b : ℕ → ℝ) (k : ℕ) :
    (∑ h ∈ Finset.range (k + 1), ((Nat.choose k h : ℝ) * a (h + 1) * b (k - h) +
       (Nat.choose k h : ℝ) * a h * b (k - h + 1))) =
    ∑ h ∈ Finset.range (k + 2), (Nat.choose (k + 1) h : ℝ) * a h * b (k + 1 - h) := by
  rw [Finset.sum_add_distrib]
  have h_shift : ∀ h ∈ Finset.range (k + 1), k - h + 1 = k + 1 - h := fun h hh ↦ by
    have := Finset.mem_range.mp hh; omega
  have h_second : (∑ h ∈ Finset.range (k + 1), (Nat.choose k h : ℝ) * a h * b (k - h + 1)) =
      a 0 * b (k + 1) +
        ∑ h ∈ Finset.range (k + 1), (Nat.choose k (h + 1) : ℝ) * a (h + 1) * b (k - h) := by
    calc (∑ h ∈ Finset.range (k + 1), (Nat.choose k h : ℝ) * a h * b (k - h + 1))
        = ∑ h ∈ Finset.range (k + 1), (Nat.choose k h : ℝ) * a h * b (k + 1 - h) :=
          Finset.sum_congr rfl fun h hh ↦ by rw [h_shift h hh]
      _ = (∑ h ∈ Finset.range k, (Nat.choose k (h + 1) : ℝ) * a (h + 1) * b (k - h)) +
            a 0 * b (k + 1) := by
          simpa using Finset.sum_range_succ'
            (fun h ↦ (Nat.choose k h : ℝ) * a h * b (k + 1 - h)) k
      _ = a 0 * b (k + 1) +
            ∑ h ∈ Finset.range (k + 1), (Nat.choose k (h + 1) : ℝ) * a (h + 1) * b (k - h) := by
          rw [add_comm, Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul,
            zero_mul, add_zero]
  rw [h_second, Finset.sum_range_succ' (fun h ↦ (Nat.choose (k + 1) h : ℝ) * a h * b (k + 1 - h))
    (k + 1)]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
  have h_reassoc :
      (∑ x ∈ Finset.range (k + 1), (Nat.choose k x : ℝ) * a (x + 1) * b (k - x)) +
        (a 0 * b (k + 1) +
          ∑ h ∈ Finset.range (k + 1), (Nat.choose k (h + 1) : ℝ) * a (h + 1) * b (k - h)) =
      ((∑ x ∈ Finset.range (k + 1), (Nat.choose k x : ℝ) * a (x + 1) * b (k - x)) +
        ∑ h ∈ Finset.range (k + 1), (Nat.choose k (h + 1) : ℝ) * a (h + 1) * b (k - h)) +
        a 0 * b (k + 1) := by ring
  rw [h_reassoc, ← Finset.sum_add_distrib]
  refine congrArg (· + _) (Finset.sum_congr rfl fun h _ ↦ ?_)
  rw [Nat.choose_succ_succ, Nat.cast_add]; ring
/-- Along any solution `p` of the network SIRS model, the time derivative of the $k$-th derivative
state `sirsDerivSeq W γ δ (p s) k` within $[0, \infty)$ is `sirsDerivSeq W γ δ (p t) (k + 1)`. -/
theorem hasDerivWithinAt_sirsDerivSeq_of_isSIRSSolution [Fintype V] {W : Matrix V V ℝ}
    {γ δ : V → ℝ} {p : ℝ → SIRSState V} (hp : IsSIRSSolution W γ δ p) (k : ℕ)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) : HasDerivWithinAt (fun s ↦ sirsDerivSeq W γ δ (p s) k)
      (sirsDerivSeq W γ δ (p t) (k + 1)) (Ici 0) t := by
  induction k using Nat.strong_induction_on generalizing t with
  | ind k ih =>
    rcases k with _ | k
    · have h0 : (fun s ↦ sirsDerivSeq W γ δ (p s) 0) = p :=
        funext fun s ↦ sirsDerivSeq_zero W γ δ (p s)
      rw [h0, Nat.zero_add, sirsDerivSeq_one]; exact isSIRSSolution_iff.mp hp t ht
    · have ih_x (i : V) (m : ℕ) (hm : m ≤ k) :
          HasDerivWithinAt (fun s ↦ (sirsDerivSeq W γ δ (p s) m).1 i)
            ((sirsDerivSeq W γ δ (p t) (m + 1)).1 i) (Ici 0) t :=
        (projXL i).hasFDerivAt.comp_hasDerivWithinAt t (ih m (Nat.lt_succ_of_le hm) ht)
      have ih_y (i : V) (m : ℕ) (hm : m ≤ k) :
          HasDerivWithinAt (fun s ↦ (sirsDerivSeq W γ δ (p s) m).2.1 i)
            ((sirsDerivSeq W γ δ (p t) (m + 1)).2.1 i) (Ici 0) t :=
        (projYL i).hasFDerivAt.comp_hasDerivWithinAt t (ih m (Nat.lt_succ_of_le hm) ht)
      have ih_z (i : V) (m : ℕ) (hm : m ≤ k) :
          HasDerivWithinAt (fun s ↦ (sirsDerivSeq W γ δ (p s) m).2.2 i)
            ((sirsDerivSeq W γ δ (p t) (m + 1)).2.2 i) (Ici 0) t :=
        (projZL i).hasFDerivAt.comp_hasDerivWithinAt t (ih m (Nat.lt_succ_of_le hm) ht)
      have hI (i : V) : HasDerivWithinAt
          (fun s ↦ ∑ j : V, W i j * ∑ h ∈ Finset.range (k + 1),
            (Nat.choose k h : ℝ) * (sirsDerivSeq W γ δ (p s) h).2.1 j *
              (sirsDerivSeq W γ δ (p s) (k - h)).1 i)
          (∑ j : V, W i j * ∑ h ∈ Finset.range (k + 2),
            (Nat.choose (k + 1) h : ℝ) * (sirsDerivSeq W γ δ (p t) h).2.1 j *
              (sirsDerivSeq W γ δ (p t) (k + 1 - h)).1 i) (Ici 0) t := by
        refine HasDerivWithinAt.fun_sum fun j _ ↦ ?_
        have hsum := HasDerivWithinAt.fun_sum (u := Finset.range (k + 1))
          (A := fun h s ↦ (Nat.choose k h : ℝ) * (sirsDerivSeq W γ δ (p s) h).2.1 j *
            (sirsDerivSeq W γ δ (p s) (k - h)).1 i)
          (A' := fun h ↦ (Nat.choose k h : ℝ) * (sirsDerivSeq W γ δ (p t) (h + 1)).2.1 j *
              (sirsDerivSeq W γ δ (p t) (k - h)).1 i +
            (Nat.choose k h : ℝ) * (sirsDerivSeq W γ δ (p t) h).2.1 j *
              (sirsDerivSeq W γ δ (p t) (k - h + 1)).1 i)
          (fun h hh ↦ by
            have hh_le : h ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
            exact (((ih_y j h hh_le).const_mul (Nat.choose k h : ℝ)).mul
              (ih_x i (k - h) (Nat.sub_le k h))).congr_deriv (by ring))
        exact (hsum.congr_deriv (leibniz_binomial_sum_step
          (fun m ↦ (sirsDerivSeq W γ δ (p t) m).2.1 j)
          (fun m ↦ (sirsDerivSeq W γ δ (p t) m).1 i) k)).const_mul (W i j)
      have hx : HasDerivWithinAt (fun s ↦ (sirsDerivSeq W γ δ (p s) (k + 1)).1)
          (sirsDerivSeq W γ δ (p t) (k + 2)).1 (Ici 0) t := hasDerivWithinAt_pi.mpr fun i ↦ by
        rw [show (fun s ↦ (sirsDerivSeq W γ δ (p s) (k + 1)).1 i) = _ from
          funext fun s ↦ sirsDerivSeq_succ_x W γ δ (p s) k i, sirsDerivSeq_succ_x W γ δ (p t) _ i]
        exact (hI i).neg.add ((ih_z i k le_rfl).const_mul (δ i))
      have hy : HasDerivWithinAt (fun s ↦ (sirsDerivSeq W γ δ (p s) (k + 1)).2.1)
          (sirsDerivSeq W γ δ (p t) (k + 2)).2.1 (Ici 0) t := hasDerivWithinAt_pi.mpr fun i ↦ by
        rw [show (fun s ↦ (sirsDerivSeq W γ δ (p s) (k + 1)).2.1 i) = _ from
          funext fun s ↦ formula_derivazione_k W γ δ (p s) k i, formula_derivazione_k]
        exact (hI i).sub ((ih_y i k le_rfl).const_mul (γ i))
      have hz : HasDerivWithinAt (fun s ↦ (sirsDerivSeq W γ δ (p s) (k + 1)).2.2)
          (sirsDerivSeq W γ δ (p t) (k + 2)).2.2 (Ici 0) t := hasDerivWithinAt_pi.mpr fun i ↦ by
        rw [show (fun s ↦ (sirsDerivSeq W γ δ (p s) (k + 1)).2.2 i) = _ from
          funext fun s ↦ sirsDerivSeq_succ_z W γ δ (p s) k i, sirsDerivSeq_succ_z W γ δ (p t) _ i]
        exact ((ih_y i k le_rfl).const_mul (γ i)).sub ((ih_z i k le_rfl).const_mul (δ i))
      exact hx.prodMk (hy.prodMk hz)
/-- Along any solution `p` of the network SIRS model, the $k$-th iterated derivative within
$[0, \infty)$ equals `sirsDerivSeq W γ δ (p t) k`. -/
theorem iteratedDerivWithin_eq_sirsDerivSeq [Fintype V] {W : Matrix V V ℝ} {γ δ : V → ℝ}
    {p : ℝ → SIRSState V} (hp : IsSIRSSolution W γ δ p) (k : ℕ) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    iteratedDerivWithin k p (Ici 0) t = sirsDerivSeq W γ δ (p t) k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDerivWithin_succ]
    exact ((hasDerivWithinAt_sirsDerivSeq_of_isSIRSSolution hp k ht).congr
      (fun _ hs ↦ ih hs) (ih ht)).derivWithin (uniqueDiffOn_Ici 0 t ht)
/-- Componentwise $k$-th iterated derivative of $y_i(t)$ along a forward solution. -/
theorem iteratedDerivWithin_y_eq_sirsDerivSeq [Fintype V] {W : Matrix V V ℝ} {γ δ : V → ℝ}
    {p : ℝ → SIRSState V} (hp : IsSIRSSolution W γ δ p) (k : ℕ) {t : ℝ} (ht : t ∈ Ici (0 : ℝ))
    (i : V) : iteratedDerivWithin k (fun s ↦ (p s).2.1 i) (Ici 0) t =
      (sirsDerivSeq W γ δ (p t) k).2.1 i := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDerivWithin_succ]
    have hd := (projYL i).hasFDerivAt.comp_hasDerivWithinAt t
      (hasDerivWithinAt_sirsDerivSeq_of_isSIRSSolution hp k ht)
    exact (hd.congr (fun _ hs ↦ ih hs) (ih ht)).derivWithin (uniqueDiffOn_Ici 0 t ht)
/-- Count of blocked intermediate nodes $m(\Lambda)$ with $z_k(0) = 1$ along a directed path
$\Lambda$ in `W.toQuiver` (Appendix B, Lemma 6, p. 5). -/
def sirsPathBlockedCount (W : Matrix V V ℝ) (p₀ : SIRSState V) :
    ∀ {i j : V}, @Quiver.Path V W.toQuiver i j → ℕ
  | _, _, @Quiver.Path.nil _ W.toQuiver _ => 0
  | _, _, @Quiver.Path.cons _ W.toQuiver _ b _ q _ =>
      sirsPathBlockedCount W p₀ q + @ite _ (p₀.2.2 b = 1) (Classical.propDecidable _) 1 0
/-- Effective derivative order $\alpha(\Lambda) + m(\Lambda)$ of a path $\Lambda$ in
`W.toQuiver`. -/
def sirsPathEffectiveDelay (W : Matrix V V ℝ) (p₀ : SIRSState V) {i j : V}
    (Λ : @Quiver.Path V W.toQuiver i j) : ℕ :=
  (@Quiver.Path.length V W.toQuiver i j Λ) + sirsPathBlockedCount W p₀ Λ
/-- Concrete `Fin 3` interaction matrix for the counterexample to the arbitrary-target phrasing of
Lemma 6 (`arXiv:2604.21065v1`, Appendix B, lines 709–720). -/
def counterexampleW : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 1, 0], ![1, 0, 1], ![1, 1, 0]]
/-- Concrete `Fin 3` initial state $p_0 \in \mathcal{X}$ with $x(0) = (1, 1/2, 1/2)$,
$y(0) = (0, 1/2, 1/2)$, $z(0) = (0, 0, 0)$. -/
def counterexampleP0 : SIRSState (Fin 3) := (![1, 1 / 2, 1 / 2], ![0, 1 / 2, 1/ 2], ![0, 0, 0])
theorem isIrreducible_counterexampleW : counterexampleW.IsIrreducible := by
  have hnonneg : ∀ i j : Fin 3, 0 ≤ counterexampleW i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [counterexampleW]
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnonneg]; intro i j; refine ⟨4, by decide, ?_⟩
  simp only [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, pow_add, pow_one, Matrix.mul_apply,
    Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num [counterexampleW]
theorem counterexampleP0_mem_sirsStateSpace : counterexampleP0 ∈ sirsStateSpace (Fin 3) := by
  rw [mem_sirsStateSpace_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> (fin_cases i <;> norm_num [counterexampleP0])
/-- **Compiling Counterexample to Arbitrary-Node Phrasing of Lemma 6**
(`arXiv:2604.21065v1`, Appendix B, lines 709–720):
On $V = \mathrm{Fin}\, 3$ with irreducible `counterexampleW`, $\gamma = \delta = \mathbf{1}$,
and `counterexampleP0` $\in \mathcal{X}$, $y_0(0) = 0$ and $y_2(0) = 1/2 > 0$. The unique shortest
path from $0$ to $2$ has $\alpha_{02} = 2$ and $m_{02} = 0$, yet $\dot{y}_0(0) = 1/2 > 0$ and
$\ddot{y}_0(0) = -1 < 0$. -/
theorem lemma_positiveness_arbitrary_node_counterexample :
    counterexampleW.IsIrreducible ∧ counterexampleP0 ∈ sirsStateSpace (Fin 3) ∧
    counterexampleP0.2.1 0 = 0 ∧ 0 < counterexampleP0.2.1 2 ∧ counterexampleW 0 2 = 0 ∧
    (∃ Λ : @Quiver.Path (Fin 3) counterexampleW.toQuiver 0 2,
      (@Quiver.Path.length (Fin 3) counterexampleW.toQuiver 0 2 Λ) = 2 ∧
      (∀ Λ' : @Quiver.Path (Fin 3) counterexampleW.toQuiver 0 2,
        2 ≤ (@Quiver.Path.length (Fin 3) counterexampleW.toQuiver 0 2 Λ')) ∧
      sirsPathBlockedCount counterexampleW counterexampleP0 Λ = 0 ∧
      sirsPathEffectiveDelay counterexampleW counterexampleP0 Λ = 2) ∧
    (sirsDerivSeq counterexampleW 1 1 counterexampleP0 1).2.1 0 = 1 / 2 ∧
    (sirsDerivSeq counterexampleW 1 1 counterexampleP0 2).2.1 0 = -1 ∧
    ¬ (0 < (sirsDerivSeq counterexampleW 1 1 counterexampleP0 2).2.1 0) ∧
    (∃ p : ℝ → SIRSState (Fin 3), p 0 = counterexampleP0 ∧ IsSIRSSolution counterexampleW 1 1 p ∧
      iteratedDerivWithin 1 (fun s ↦ (p s).2.1 0) (Ici 0) 0 = 1 / 2 ∧
      iteratedDerivWithin 2 (fun s ↦ (p s).2.1 0) (Ici 0) 0 = -1 ∧
      ¬ (0 < iteratedDerivWithin 2 (fun s ↦ (p s).2.1 0) (Ici 0) 0)) := by
  have h01 : (0 : ℝ) < counterexampleW 0 1 := by norm_num [counterexampleW]
  have h12 : (0 : ℝ) < counterexampleW 1 2 := by norm_num [counterexampleW]
  let Λ : @Quiver.Path (Fin 3) counterexampleW.toQuiver 0 2 :=
    @Quiver.Path.cons (Fin 3) counterexampleW.toQuiver 0 1 2
      (@Quiver.Path.cons (Fin 3) counterexampleW.toQuiver 0 0 1
        (@Quiver.Path.nil (Fin 3) counterexampleW.toQuiver 0) (PLift.up h01)) (PLift.up h12)
  have hmin : ∀ Λ' : @Quiver.Path (Fin 3) counterexampleW.toQuiver 0 2,
      2 ≤ (@Quiver.Path.length (Fin 3) counterexampleW.toQuiver 0 2 Λ') := fun Λ' ↦ by
    cases Λ' with
    | @cons b _ q e =>
      cases q with
      | nil =>
        have h02 : (0 : ℝ) < counterexampleW 0 2 := e.down
        norm_num [counterexampleW] at h02
      | @cons _ _ q' _ =>
        simp only [Quiver.Path.length_cons]
        omega
  have h_y1 : (sirsDerivSeq counterexampleW 1 1 counterexampleP0 1).2.1 0 = 1 / 2 := by
    rw [sirsDerivSeq_one, sirsVectorField_snd_fst]
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, counterexampleW, counterexampleP0]
  have h_y2 : (sirsDerivSeq counterexampleW 1 1 counterexampleP0 2).2.1 0 = -1 := by
    rw [formula_derivazione_k]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self,
      sirsDerivSeq_zero, sirsDerivSeq_one, sirsVectorField_fst, sirsVectorField_snd_fst,
      Fin.sum_univ_three]
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, counterexampleW, counterexampleP0]
  have hsol_ex : ∃ p : ℝ → SIRSState (Fin 3), p 0 = counterexampleP0 ∧
      IsSIRSSolution counterexampleW 1 1 p ∧
      iteratedDerivWithin 1 (fun s ↦ (p s).2.1 0) (Ici 0) 0 = 1 / 2 ∧
      iteratedDerivWithin 2 (fun s ↦ (p s).2.1 0) (Ici 0) 0 = -1 ∧
      ¬ (0 < iteratedDerivWithin 2 (fun s ↦ (p s).2.1 0) (Ici 0) 0) := by
    obtain ⟨p, hp0, hpsol, _⟩ := lemma_well_pos isIrreducible_counterexampleW.nonneg
      (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) counterexampleP0_mem_sirsStateSpace
    have hp_sirs : IsSIRSSolution counterexampleW 1 1 p :=
      isSIRSSolution_iff.mpr fun t ht ↦ (hpsol t ht).2.hasDerivWithinAt
    have hd1 := iteratedDerivWithin_y_eq_sirsDerivSeq hp_sirs 1 le_rfl 0
    have hd2 := iteratedDerivWithin_y_eq_sirsDerivSeq hp_sirs 2 le_rfl 0
    rw [hp0, h_y1] at hd1; rw [hp0, h_y2] at hd2
    exact ⟨p, hp0, hp_sirs, hd1, hd2, by linarith⟩
  refine ⟨isIrreducible_counterexampleW, counterexampleP0_mem_sirsStateSpace,
    by norm_num [counterexampleP0], by norm_num [counterexampleP0],
    by norm_num [counterexampleW], ⟨Λ, by simp [Λ], hmin, ?_, ?_⟩, h_y1, h_y2, by linarith,
    hsol_ex⟩
  · simp [Λ, sirsPathBlockedCount, counterexampleP0]
  · simp [Λ, sirsPathEffectiveDelay, sirsPathBlockedCount, counterexampleP0]
private def pathConsLeft {W : Matrix V V ℝ} {i k : V} (e : @Quiver.Hom V W.toQuiver i k) :
    ∀ {j : V}, @Quiver.Path V W.toQuiver k j → @Quiver.Path V W.toQuiver i j
  | _, @Quiver.Path.nil _ W.toQuiver _ =>
      @Quiver.Path.cons V W.toQuiver i i k (@Quiver.Path.nil V W.toQuiver i) e
  | _, @Quiver.Path.cons _ W.toQuiver _ b c q e' =>
      @Quiver.Path.cons V W.toQuiver i b c (pathConsLeft e q) e'
private theorem pathConsLeft_effectiveDelay (W : Matrix V V ℝ) (p₀ : SIRSState V)
    {i k j : V} (e : @Quiver.Hom V W.toQuiver i k) (Λ : @Quiver.Path V W.toQuiver k j) :
    sirsPathEffectiveDelay W p₀ (pathConsLeft e Λ) =
      sirsPathEffectiveDelay W p₀ Λ + 1 +
        @ite _ (p₀.2.2 i = 1) (Classical.propDecidable _) 1 0 := by
  induction Λ with
  | nil => simp [pathConsLeft, sirsPathEffectiveDelay, sirsPathBlockedCount]
  | @cons b c q e' ih =>
    simp only [pathConsLeft, sirsPathEffectiveDelay, Quiver.Path.length_cons,
      sirsPathBlockedCount] at ih ⊢; omega
private theorem path_unconsLeft (W : Matrix V V ℝ) (p₀ : SIRSState V) {i j : V}
    (Λ : @Quiver.Path V W.toQuiver i j) (hlen : 0 < (@Quiver.Path.length V W.toQuiver i j Λ)) :
    ∃ (k : V) (_ : 0 < W i k) (Λ' : @Quiver.Path V W.toQuiver k j),
      sirsPathEffectiveDelay W p₀ Λ =
        sirsPathEffectiveDelay W p₀ Λ' + 1 +
          @ite _ (p₀.2.2 i = 1) (Classical.propDecidable _) 1 0 := by
  induction Λ with
  | nil => simp at hlen
  | @cons b c q e ih =>
    rcases Nat.eq_zero_or_pos (@Quiver.Path.length V W.toQuiver i b q) with hq0 | hq_pos
    · have hib : i = b := @Quiver.Path.eq_of_length_zero V W.toQuiver i b q hq0; subst hib
      have hq_nil : q = @Quiver.Path.nil V W.toQuiver i := by
        cases q with | nil => rfl | cons _ _ => simp at hq0
      subst hq_nil; refine ⟨c, e.down, @Quiver.Path.nil V W.toQuiver c, ?_⟩
      simp [sirsPathEffectiveDelay, sirsPathBlockedCount]
    · obtain ⟨k, hWik, q', hdelay⟩ := ih hq_pos
      refine ⟨k, hWik, @Quiver.Path.cons V W.toQuiver k b c q' e, ?_⟩
      simp only [sirsPathEffectiveDelay, Quiver.Path.length_cons,
        sirsPathBlockedCount] at hdelay ⊢; omega
/-- When $W$ is irreducible and $p_0 \in \mathcal{X}$ has $y(0) \ne \mathbf{0}$, every node
$i \in V$ has at least one directed path in `W.toQuiver` to some node $j$ with $y_j(0) > 0$. -/
theorem exists_effectiveDelay_to_pos_y {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    {p₀ : SIRSState V} (hp₀ : p₀ ∈ sirsStateSpace V) (hy₀ : p₀.2.1 ≠ 0) (i : V) :
    ∃ d : ℕ, ∃ j : V, 0 < p₀.2.1 j ∧
      ∃ Λ : @Quiver.Path V W.toQuiver i j, sirsPathEffectiveDelay W p₀ Λ = d := by
  have ⟨j, hj⟩ : ∃ j : V, 0 < p₀.2.1 j := by
    by_contra! hle
    exact hy₀ (funext fun j ↦ le_antisymm (hle j) ((mem_sirsStateSpace_iff.mp hp₀).1 j).2.1)
  obtain ⟨Λ, _⟩ := hW.connected i j; exact ⟨sirsPathEffectiveDelay W p₀ Λ, j, hj, Λ, rfl⟩
/-- Minimum effective delay $r_i = \min_{j : y_j(0) > 0} (\alpha_{ij} + m_{ij})$ from node $i$ to
$\mathrm{supp}(y(0))$ in `W.toQuiver`. -/
def sirsMinEffectiveDelay {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    {p₀ : SIRSState V} (hp₀ : p₀ ∈ sirsStateSpace V) (hy₀ : p₀.2.1 ≠ 0) (i : V) : ℕ := by
  classical exact Nat.find (exists_effectiveDelay_to_pos_y hW hp₀ hy₀ i)
theorem sirsMinEffectiveDelay_spec {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    {p₀ : SIRSState V} (hp₀ : p₀ ∈ sirsStateSpace V) (hy₀ : p₀.2.1 ≠ 0) (i : V) :
    ∃ j : V, 0 < p₀.2.1 j ∧ ∃ Λ : @Quiver.Path V W.toQuiver i j,
        sirsPathEffectiveDelay W p₀ Λ = sirsMinEffectiveDelay hW hp₀ hy₀ i := by
  classical exact Nat.find_spec (exists_effectiveDelay_to_pos_y hW hp₀ hy₀ i)
theorem sirsMinEffectiveDelay_le {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    {p₀ : SIRSState V} (hp₀ : p₀ ∈ sirsStateSpace V) (hy₀ : p₀.2.1 ≠ 0) {i j : V}
    (hj : 0 < p₀.2.1 j) (Λ : @Quiver.Path V W.toQuiver i j) :
    sirsMinEffectiveDelay hW hp₀ hy₀ i ≤ sirsPathEffectiveDelay W p₀ Λ := by
  classical exact Nat.find_le ⟨j, hj, Λ, rfl⟩
theorem sirsMinEffectiveDelay_eq_zero_iff {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    {p₀ : SIRSState V} (hp₀ : p₀ ∈ sirsStateSpace V) (hy₀ : p₀.2.1 ≠ 0) (i : V) :
    sirsMinEffectiveDelay hW hp₀ hy₀ i = 0 ↔ 0 < p₀.2.1 i := by
  constructor
  · intro h0; obtain ⟨j, hj, Λ, hΛ⟩ := sirsMinEffectiveDelay_spec hW hp₀ hy₀ i
    rw [h0, sirsPathEffectiveDelay] at hΛ
    have hlen : (@Quiver.Path.length V W.toQuiver i j Λ) = 0 := by omega
    rwa [@Quiver.Path.eq_of_length_zero V W.toQuiver i j Λ hlen]
  · intro hi
    simpa [sirsPathEffectiveDelay, sirsPathBlockedCount] using
      sirsMinEffectiveDelay_le hW hp₀ hy₀ hi (@Quiver.Path.nil V W.toQuiver i)
private theorem sirsMinEffectiveDelay_le_step {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    {p₀ : SIRSState V} (hp₀ : p₀ ∈ sirsStateSpace V) (hy₀ : p₀.2.1 ≠ 0) {i k : V}
    (hWik : 0 < W i k) : sirsMinEffectiveDelay hW hp₀ hy₀ i ≤
      sirsMinEffectiveDelay hW hp₀ hy₀ k + 1 +
        @ite _ (p₀.2.2 i = 1) (Classical.propDecidable _) 1 0 := by
  classical obtain ⟨j, hj, Λ', hΛ'⟩ := sirsMinEffectiveDelay_spec hW hp₀ hy₀ k
  have hle := sirsMinEffectiveDelay_le hW hp₀ hy₀ hj (pathConsLeft (PLift.up hWik) Λ')
  rwa [pathConsLeft_effectiveDelay, hΛ'] at hle
private theorem sirsMinEffectiveDelay_exists_step {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    {p₀ : SIRSState V} (hp₀ : p₀ ∈ sirsStateSpace V) (hy₀ : p₀.2.1 ≠ 0) {i : V}
    (hi : p₀.2.1 i = 0) : ∃ k : V, 0 < W i k ∧
      sirsMinEffectiveDelay hW hp₀ hy₀ i =
        sirsMinEffectiveDelay hW hp₀ hy₀ k + 1 +
          @ite _ (p₀.2.2 i = 1) (Classical.propDecidable _) 1 0 := by
  classical obtain ⟨j, hj, Λ, hΛ⟩ := sirsMinEffectiveDelay_spec hW hp₀ hy₀ i
  have hlen : 0 < (@Quiver.Path.length V W.toQuiver i j Λ) := by
    by_contra! h0
    have hij := @Quiver.Path.eq_of_length_zero V W.toQuiver i j Λ (Nat.eq_zero_of_le_zero h0)
    subst hij; linarith
  obtain ⟨k, hWik, Λ', hdelay⟩ := path_unconsLeft W p₀ Λ hlen
  refine ⟨k, hWik, le_antisymm (sirsMinEffectiveDelay_le_step hW hp₀ hy₀ hWik) ?_⟩
  have hle_k := sirsMinEffectiveDelay_le hW hp₀ hy₀ hj Λ'; omega
/-- **Repaired Lemma 6 (`\label{lemma:positivness}`, Appendix B)**:
For $p_0 \in \mathcal{X}$ with $y(0) \ne \mathbf{0}$, irreducible $W$, and $\delta > 0$, let
$r_i = \mathrm{sirsMinEffectiveDelay}\; hW\; hp_0\; hy_0\; i$. Then $y_i^{(\beta)}(0) = 0$ for
all $\beta < r_i$ and $y_i^{(r_i)}(0) > 0$. -/
theorem lemma_positiveness [Fintype V] {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    {γ δ : V → ℝ} (hδ : ∀ i, 0 < δ i) {p₀ : SIRSState V} (hp₀ : p₀ ∈ sirsStateSpace V)
    (hy₀ : p₀.2.1 ≠ 0) : ∀ (β : ℕ) (i : V),
      (β < sirsMinEffectiveDelay hW hp₀ hy₀ i → (sirsDerivSeq W γ δ p₀ β).2.1 i = 0) ∧
      (β = sirsMinEffectiveDelay hW hp₀ hy₀ i → 0 < (sirsDerivSeq W γ δ p₀ β).2.1 i) := by
  classical
  have hp₀_mem := mem_sirsStateSpace_iff.mp hp₀
  intro β; induction β using Nat.strong_induction_on with
  | ind β ih =>
    intro i; rcases β with _ | k
    · simp only [sirsDerivSeq_zero]
      refine ⟨fun hlt ↦ ?_, fun heq ↦ (sirsMinEffectiveDelay_eq_zero_iff hW hp₀ hy₀ i).mp heq.symm⟩
      have hnot := (sirsMinEffectiveDelay_eq_zero_iff hW hp₀ hy₀ i).not.mp hlt.ne'
      exact le_antisymm (not_lt.mp hnot) (hp₀_mem.1 i).2.1
    · by_cases hkr : k + 1 ≤ sirsMinEffectiveDelay hW hp₀ hy₀ i
      · have hyi_zero : ∀ m ≤ k, (sirsDerivSeq W γ δ p₀ m).2.1 i = 0 := fun m hm ↦
          (ih m (Nat.lt_succ_of_le hm) i).1 (Nat.lt_of_le_of_lt hm hkr)
        have hyi0 : p₀.2.1 i = 0 := by
          simpa only [sirsDerivSeq_zero] using hyi_zero 0 (Nat.zero_le k)
        have hyik : (sirsDerivSeq W γ δ p₀ k).2.1 i = 0 := hyi_zero k le_rfl
        have hsum_i : p₀.1 i + p₀.2.2 i = 1 := by linarith [hp₀_mem.2 i, hyi0]
        by_cases hzi : p₀.2.2 i = 1
        · have hxi0 : p₀.1 i = 0 := by linarith
          have hxi1 : (sirsDerivSeq W γ δ p₀ 1).1 i = δ i := by
            rw [sirsDerivSeq_one, sirsVectorField_fst, hxi0, hzi]; ring
          have h_term (v : V) : W i v * (∑ h ∈ Finset.range (k + 1),
                (Nat.choose k h : ℝ) * (sirsDerivSeq W γ δ p₀ h).2.1 v *
                  (sirsDerivSeq W γ δ p₀ (k - h)).1 i) =
              if k = 0 then 0
              else W i v * ((k : ℝ) * (sirsDerivSeq W γ δ p₀ (k - 1)).2.1 v * δ i) := by
            rcases eq_or_lt_of_le (hW.nonneg i v) with hW0 | hW_pos
            · simp [← hW0]
            · have hstep := sirsMinEffectiveDelay_le_step hW hp₀ hy₀ hW_pos
              simp only [hzi, ↓reduceIte] at hstep
              rcases Nat.eq_zero_or_pos k with rfl | hk_pos
              · simp [hxi0]
              · simp only [hk_pos.ne', ↓reduceIte]; congr 1; rw [Finset.sum_eq_single (k - 1)]
                · have hk1 : Nat.choose k (k - 1) = k := by
                    rw [← Nat.choose_symm (Nat.sub_le k 1), Nat.sub_sub_self hk_pos,
                      Nat.choose_one_right]
                  rw [show k - (k - 1) = 1 by omega, hk1, hxi1]
                · intro h hh hne; have hh_lt : h < k + 1 := Finset.mem_range.mp hh
                  rcases eq_or_ne h k with rfl | h_ne_k
                  · simp [hxi0]
                  · rw [(ih h hh_lt v).1 (by omega)]; ring
                · exact fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega)))
          have hform : (sirsDerivSeq W γ δ p₀ (k + 1)).2.1 i = if k = 0 then 0 else
                ∑ v : V, W i v * ((k : ℝ) * (sirsDerivSeq W γ δ p₀ (k - 1)).2.1 v * δ i) := by
            rw [formula_derivazione_k, hyik, mul_zero, sub_zero]; split_ifs with hk0
            · exact Finset.sum_eq_zero fun v _ ↦ by rw [h_term v]; simp [hk0]
            · exact Finset.sum_congr rfl fun v _ ↦ by rw [h_term v]; simp [hk0]
          refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_⟩
          · rw [hform]; split_ifs with hk0
            · rfl
            · refine Finset.sum_eq_zero fun v _ ↦ ?_
              rcases eq_or_lt_of_le (hW.nonneg i v) with hW0 | hW_pos
              · simp [← hW0]
              · have hstep := sirsMinEffectiveDelay_le_step hW hp₀ hy₀ hW_pos
                simp only [hzi, ↓reduceIte] at hstep
                rw [(ih (k - 1) (by omega) v).1 (by omega)]; ring
          · obtain ⟨vstar, hWvstar, hstep_eq⟩ := sirsMinEffectiveDelay_exists_step hW hp₀ hy₀ hyi0
            simp only [hzi, ↓reduceIte] at hstep_eq; have hk_pos : 0 < k := by omega
            rw [hform]; simp only [hk_pos.ne', ↓reduceIte]
            refine Finset.sum_pos' (fun v _ ↦ ?_) ⟨vstar, Finset.mem_univ vstar, ?_⟩
            · rcases eq_or_lt_of_le (hW.nonneg i v) with hW0 | hW_pos
              · simp [← hW0]
              · have hstep := sirsMinEffectiveDelay_le_step hW hp₀ hy₀ hW_pos
                simp only [hzi, ↓reduceIte] at hstep
                have h_le_rv : k - 1 ≤ sirsMinEffectiveDelay hW hp₀ hy₀ v := by omega
                have hy_nn : 0 ≤ (sirsDerivSeq W γ δ p₀ (k - 1)).2.1 v := by
                  rcases eq_or_lt_of_le h_le_rv with h_eq | h_lt
                  · exact ((ih (k - 1) (by omega) v).2 h_eq).le
                  · rw [(ih (k - 1) (by omega) v).1 h_lt]
                exact mul_nonneg (hW.nonneg i v)
                  (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hy_nn) (hδ i).le)
            · have hy_pos := (ih (k - 1) (by omega) vstar).2 (by omega)
              exact mul_pos hWvstar (mul_pos (mul_pos (Nat.cast_pos.mpr hk_pos) hy_pos) (hδ i))
        · have hxi_pos : 0 < p₀.1 i := by
            linarith [lt_of_le_of_ne (mem_sirsStateSpace_le_one hp₀ i).2.2 hzi]
          have h_term (v : V) : W i v * (∑ h ∈ Finset.range (k + 1),
                (Nat.choose k h : ℝ) * (sirsDerivSeq W γ δ p₀ h).2.1 v *
                  (sirsDerivSeq W γ δ p₀ (k - h)).1 i) =
              W i v * ((sirsDerivSeq W γ δ p₀ k).2.1 v * p₀.1 i) := by
            rcases eq_or_lt_of_le (hW.nonneg i v) with hW0 | hW_pos
            · simp [← hW0]
            · have hstep := sirsMinEffectiveDelay_le_step hW hp₀ hy₀ hW_pos
              simp only [hzi, ↓reduceIte, add_zero] at hstep; congr 1; rw [Finset.sum_eq_single k]
              · simp
              · intro h hh hne; have hh_lt : h < k + 1 := Finset.mem_range.mp hh
                rw [(ih h hh_lt v).1 (by omega)]; ring
              · exact fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self k)))
          have hform : (sirsDerivSeq W γ δ p₀ (k + 1)).2.1 i =
              ∑ v : V, W i v * ((sirsDerivSeq W γ δ p₀ k).2.1 v * p₀.1 i) := by
            rw [formula_derivazione_k, hyik, mul_zero, sub_zero]
            exact Finset.sum_congr rfl fun v _ ↦ h_term v
          refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_⟩
          · rw [hform]; refine Finset.sum_eq_zero fun v _ ↦ ?_
            rcases eq_or_lt_of_le (hW.nonneg i v) with hW0 | hW_pos
            · simp [← hW0]
            · have hstep := sirsMinEffectiveDelay_le_step hW hp₀ hy₀ hW_pos
              simp only [hzi, ↓reduceIte, add_zero] at hstep
              rw [(ih k (Nat.lt_succ_self k) v).1 (by omega)]; ring
          · obtain ⟨vstar, hWvstar, hstep_eq⟩ := sirsMinEffectiveDelay_exists_step hW hp₀ hy₀ hyi0
            simp only [hzi, ↓reduceIte, add_zero] at hstep_eq; rw [hform]
            refine Finset.sum_pos' (fun v _ ↦ ?_) ⟨vstar, Finset.mem_univ vstar, ?_⟩
            · rcases eq_or_lt_of_le (hW.nonneg i v) with hW0 | hW_pos
              · simp [← hW0]
              · have hstep := sirsMinEffectiveDelay_le_step hW hp₀ hy₀ hW_pos
                simp only [hzi, ↓reduceIte, add_zero] at hstep
                have h_le_rv : k ≤ sirsMinEffectiveDelay hW hp₀ hy₀ v := by omega
                have hy_nn : 0 ≤ (sirsDerivSeq W γ δ p₀ k).2.1 v := by
                  rcases eq_or_lt_of_le h_le_rv with h_eq | h_lt
                  · exact ((ih k (Nat.lt_succ_self k) v).2 h_eq).le
                  · rw [(ih k (Nat.lt_succ_self k) v).1 h_lt]
                exact mul_nonneg (hW.nonneg i v) (mul_nonneg hy_nn hxi_pos.le)
            · have hy_pos := (ih k (Nat.lt_succ_self k) vstar).2 (by omega)
              exact mul_pos hWvstar (mul_pos hy_pos hxi_pos)
      · exact ⟨fun hlt ↦ (hkr hlt.le).elim, fun heq ↦ (hkr heq.le).elim⟩

/-- **Repaired Lemma 6 (`\label{lemma:positivness}`, Appendix B, ODE trajectory form)**:
Along any forward solution $p$ of the network SIRS model with irreducible $W$, $\delta > 0$,
$p(0) \in \mathcal{X}$, and $y(0) \ne \mathbf{0}$, let
$r_i = \mathrm{sirsMinEffectiveDelay}\; hW\; hp_0\; hy_0\; i$. Then the actual right-hand iterated
derivatives of $y_i$ at $t = 0$ satisfy $y_i^{(\beta)}(0) = 0$ for all $\beta < r_i$ and
$y_i^{(r_i)}(0) > 0$. -/
theorem lemma_positiveness_iteratedDerivWithin [Fintype V] {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    {γ δ : V → ℝ} (hδ : ∀ i, 0 < δ i) {p : ℝ → SIRSState V} (hp₀ : p 0 ∈ sirsStateSpace V)
    (hp : IsSIRSSolution W γ δ p) (hy₀ : (p 0).2.1 ≠ 0) (i : V) :
    (∀ β < sirsMinEffectiveDelay hW hp₀ hy₀ i,
      iteratedDerivWithin β (fun s ↦ (p s).2.1 i) (Ici 0) 0 = 0) ∧
    0 < iteratedDerivWithin (sirsMinEffectiveDelay hW hp₀ hy₀ i)
      (fun s ↦ (p s).2.1 i) (Ici 0) 0 := by
  have h := lemma_positiveness (γ := γ) hW hδ hp₀ hy₀
  refine ⟨fun β hβ ↦ ?_, ?_⟩
  · rw [iteratedDerivWithin_y_eq_sirsDerivSeq hp β le_rfl i]
    exact (h β i).1 hβ
  · rw [iteratedDerivWithin_y_eq_sirsDerivSeq hp _ le_rfl i]
    exact (h _ i).2 rfl

/-! ### 3. Proposition 1 (`\label{theo:system_pos}`, Section II, p. 2) -/
/-- **Proposition 1(i) (`\label{theo:system_pos}`, Section II, p. 2)**:
If $y(0) = \mathbf{0}$ and $p(0) \in \mathcal{X}$ with $\delta_i > 0$, then $y(t) = \mathbf{0}$,
$z_i(t) = z_i(0) e^{-\delta_i t}$, $x_i(t) = x_i(0) + z_i(0)(1 - e^{-\delta_i t})$, and
$\lim_{t \to +\infty} p(t) = (\mathbf{1}, \mathbf{0}, \mathbf{0})$. -/
theorem theo_system_pos_disease_free [Fintype V] {W : Matrix V V ℝ} {γ δ : V → ℝ}
    (hδ : ∀ i, 0 < δ i) {p : ℝ → SIRSState V} (hp0 : p 0 ∈ sirsStateSpace V)
    (hp : IsSIRSSolution W γ δ p) (hy0 : (p 0).2.1 = 0) :
    (∀ t ∈ Ici (0 : ℝ), (p t).2.1 = 0 ∧
      (p t).2.2 = (fun i ↦ (p 0).2.2 i * Real.exp (-δ i * t)) ∧
      (p t).1 = (fun i ↦ (p 0).1 i + (p 0).2.2 i * (1 - Real.exp (-δ i * t)))) ∧
    Tendsto p atTop (𝓝 (diseaseFreeEquilibrium V)) := by
  have hsol := y_eq_zero_of_isSIRSSolution hp hy0; refine ⟨hsol, ?_⟩
  have hexp (i : V) : Tendsto (fun t : ℝ ↦ Real.exp (-δ i * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (hδ i)) tendsto_id)
  have hx_tend : Tendsto (fun t ↦ (p t).1) atTop (𝓝 (1 : V → ℝ)) := tendsto_pi_nhds.mpr fun i ↦ by
    have h1 : Tendsto (fun t : ℝ ↦ (p 0).1 i + (p 0).2.2 i * (1 - Real.exp (-δ i * t)))
        atTop (𝓝 ((p 0).1 i + (p 0).2.2 i * (1 - 0))) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.sub (hexp i)).const_mul ((p 0).2.2 i))
    have hsum : (p 0).1 i + (p 0).2.2 i * (1 - 0) = 1 := by
      linarith [(mem_sirsStateSpace_iff.mp hp0).2 i, show (p 0).2.1 i = 0 from congrFun hy0 i]
    rw [hsum] at h1; refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (congrFun (hsol t ht).2.2 i).symm
  have hy_tend : Tendsto (fun t ↦ (p t).2.1) atTop (𝓝 (0 : V → ℝ)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hsol t ht).1.symm)
  have hz_tend : Tendsto (fun t ↦ (p t).2.2) atTop (𝓝 (0 : V → ℝ)) := tendsto_pi_nhds.mpr fun i ↦ by
    have h1 : Tendsto (fun t : ℝ ↦ (p 0).2.2 i * Real.exp (-δ i * t)) atTop (𝓝 0) := by
      simpa using (hexp i).const_mul ((p 0).2.2 i)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (congrFun (hsol t ht).2.1 i).symm
  rw [diseaseFreeEquilibrium_def]
  exact hx_tend.prodMk_nhds (hy_tend.prodMk_nhds hz_tend)
private theorem y_pos_along_path [Fintype V] {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i) {p : ℝ → SIRSState V}
    (hp0 : p 0 ∈ sirsStateSpace V) (hp : IsSIRSSolution W γ δ p) {i j : V}
    (Λ : @Quiver.Path V W.toQuiver i j) (hyj : ∀ t > 0, 0 < (p t).2.1 j) :
    ∀ t > 0, 0 < (p t).2.1 i := by
  induction Λ with
  | nil => exact hyj
  | @cons b c q e ih =>
    exact ih fun t ht ↦
      y_pos_step_along_edge hW hγ hδ hp0 hp e.down le_rfl ht fun r hr ↦ hyj r hr.1
/-- **Proposition 1(ii) (`\label{theo:system_pos}`, Section II, p. 2)**:
For irreducible $W$, $\gamma > 0, \delta > 0$, and $p(0) \in \mathcal{X}$ with $y(0) \ne 0$,
$0 < x_i(t) < 1$, $0 < y_i(t) < 1$, and $0 < z_i(t) < 1$ for all $t > 0$ and $i \in V$. -/
theorem theo_system_pos_endemic [Fintype V] {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i) {p : ℝ → SIRSState V}
    (hp0 : p 0 ∈ sirsStateSpace V) (hp : IsSIRSSolution W γ δ p) (hy0 : (p 0).2.1 ≠ 0) {t : ℝ}
    (ht : 0 < t) (i : V) : 0 < (p t).1 i ∧ (p t).1 i < 1 ∧ 0 < (p t).2.1 i ∧ (p t).2.1 i < 1 ∧
      0 < (p t).2.2 i ∧ (p t).2.2 i < 1 := by
  have hγ0 : ∀ k, 0 ≤ γ k := fun k ↦ (hγ k).le
  have hδ0 : ∀ k, 0 ≤ δ k := fun k ↦ (hδ k).le
  have hpt := mem_sirsStateSpace_iff.mp
    (mem_sirsStateSpace_of_isSIRSSolution hW.nonneg hγ0 hδ0 hp0 hp t ht.le)
  have ⟨j, hj⟩ : ∃ j : V, 0 < (p 0).2.1 j := by
    by_contra! hle
    exact hy0 (funext fun j ↦ le_antisymm (hle j) ((mem_sirsStateSpace_iff.mp hp0).1 j).2.1)
  have hyj_pos : ∀ s > 0, 0 < (p s).2.1 j := fun s hs ↦
    y_pos_of_pos_at_le hW.nonneg hγ0 hδ0 hp0 hp le_rfl hs.le hj
  have hy_all_pos : ∀ (u : V) (s : ℝ), 0 < s → 0 < (p s).2.1 u := fun u s hs ↦ by
    obtain ⟨Λ, _⟩ := hW.connected u j
    exact y_pos_along_path hW.nonneg hγ hδ hp0 hp Λ hyj_pos s hs
  have hx_pos : 0 < (p t).1 i := x_pos_of_isSIRSSolution hW.nonneg hγ hδ hp0 hp i ht
  have hy_pos : 0 < (p t).2.1 i := hy_all_pos i t ht
  have hz_pos : 0 < (p t).2.2 i :=
    z_pos_of_y_pos hW.nonneg hγ0 hδ0 hp0 hp (hγ i) le_rfl ht fun s hs ↦ hy_all_pos i s hs.1
  have hsum := hpt.2 i; exact ⟨hx_pos, by linarith, hy_pos, by linarith, hz_pos, by linarith⟩
/-- **Proposition 1 (`\label{theo:system_pos}`, Section II, p. 2)**:
Complete dichotomy for trajectories of the network SIRS epidemic model with irreducible $W$,
positive rates $\gamma > 0, \delta > 0$, and initial condition $p(0) \in \mathcal{X}$. -/
theorem theo_system_pos [Fintype V] {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i) {p : ℝ → SIRSState V}
    (hp0 : p 0 ∈ sirsStateSpace V) (hp : IsSIRSSolution W γ δ p) :
    ((p 0).2.1 = 0 →
      (∀ t ∈ Ici (0 : ℝ), (p t).2.1 = 0 ∧
        (p t).2.2 = (fun i ↦ (p 0).2.2 i * Real.exp (-δ i * t)) ∧
        (p t).1 = (fun i ↦ (p 0).1 i + (p 0).2.2 i * (1 - Real.exp (-δ i * t)))) ∧
      Tendsto p atTop (𝓝 (diseaseFreeEquilibrium V))) ∧
    ((p 0).2.1 ≠ 0 → ∀ t > 0, ∀ i : V,
      0 < (p t).1 i ∧ (p t).1 i < 1 ∧ 0 < (p t).2.1 i ∧ (p t).2.1 i < 1 ∧
      0 < (p t).2.2 i ∧ (p t).2.2 i < 1) :=
  ⟨theo_system_pos_disease_free hδ hp0 hp,
   fun hy0 _ ht i ↦ theo_system_pos_endemic hW hγ hδ hp0 hp hy0 ht i⟩
/-- **Strict positivity of endemic equilibria** (Section III, p. 2, line 290):
Every endemic equilibrium $p^* = (x^*, y^*, z^*) \in \mathcal{X}$ satisfies
$0 < x_i^* < 1$, $0 < y_i^* < 1$, and $0 < z_i^* < 1$ for all $i \in V$. -/
theorem endemic_equilibrium_pos [Fintype V] {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i)
    {p : SIRSState V} (hp : IsEndemicEquilibrium W γ δ p) (i : V) :
    0 < p.1 i ∧ p.1 i < 1 ∧ 0 < p.2.1 i ∧ p.2.1 i < 1 ∧ 0 < p.2.2 i ∧ p.2.2 i < 1 := by
  rw [isEndemicEquilibrium_iff, isSIRSEquilibrium_iff] at hp
  have hsol : IsSIRSSolution W γ δ (fun _ ↦ p) := isSIRSSolution_iff.mpr fun t _ ↦ by
    rw [hp.1.2]; exact hasDerivWithinAt_const t (Ici 0) p
  exact theo_system_pos_endemic hW hγ hδ hp.1.1 hsol hp.2 zero_lt_one i
end
end Papers.arxiv_2604_21065
