module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Atenas, Minh N. Dao, Matthew K. Tam,
   "Variable Stepsize Distributed Forward-Backward Splitting Methods as Relocated Fixed-Point
   Iterations", arXiv:2601.15531v2, https://arxiv.org/abs/2601.15531. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15531.DistributedAuxiliary

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Convergence of Relocated Distributed Forward-Backward Splitting Methods

Formalization of Proposition `\label{p:aux-2}` and Theorem `\label{t:dist-FB-convergence}` of
Atenas, Dao, and Tam (`arXiv:2601.15531v2`, *Variable Stepsize Distributed Forward-Backward
Splitting Methods as Relocated Fixed-Point Iterations*):

1. **Unconditional extended skew-coupled operator**: an $(n + p)$-block maximally monotone
   operator on `PiLp 2 (fun _ : Fin (n + p) ↦ X)` coupling $(A_0^{-1}, \dots, A_{n-2}^{-1},
   A_{n-1}, B_0^{-1}, \dots, B_{p-1}^{-1})$ via a skew-symmetric matrix, avoiding any sign
   assumption on $P_{ij}$.
2. **Resolvent asymptotics**: boundedness of $(\mathbf{x}_k)$, consensus of
   weak cluster points across coordinates, strong convergence $\mathbf{p}^{\gamma_k}(\mathbf{z}_k)
   \to 0$, weak cluster-point structure of $(\mathbf{q}^{\gamma_k}(\mathbf{z}_k))$, and weak
   convergence of $(\mathbf{x}_k)$ to $(\bar{x}, \dots, \bar{x})$ with $\bar{x} =
   J_{(\bar\gamma / d_0) A_0}(d_0^{-1} (\mathbf{M}\bar{\mathbf{z}})_0) \in
   \mathrm{zer}(\sum_i A_i + \sum_j B_j)$.
3. **Main convergence theorem**: full weak convergence of
   $(\mathbf{z}_k)$, $(\mathbf{w}_k)$, and $(\mathbf{x}_k)$ for `fbRelocator`, together with
   finite-dimensional strong convergence and residual complexity specializations.

## Main declarations

- `auxUbar`, `auxQbar`
- `distFBIter_resolvent_asymptotics`
- `distFBIter_convergence`,
  `distFBIter_convergence_of_finiteDimensional`,
  `distFBIter_residual_complexity`

## Source correspondence

- Section 4: `\label{t:dist-FB-convergence}` (`distFBIter_convergence`,
  `distFBIter_convergence_of_finiteDimensional`, `distFBIter_residual_complexity`).
- Appendix A: `\label{p:aux-2}` (`distFBIter_resolvent_asymptotics`).

## Formalization notes

- Proposition `\label{p:aux-2}` and Theorem `\label{t:dist-FB-convergence}` are proved here
  unconditionally without entrywise nonnegativity $P_{ij} \ge 0$ (which Lemma `\label{l:aux}`(i)
  omitted).
- In the proof of Proposition `\label{p:aux-2}`(ii), `\sum_{j < i} N_{ij} - d_i` is printed in
  place of `\sum_{i > j} N_{ij} - d_j`; the column-minus-diagonal coefficients sum to $0$ by
  `\ref{a:stand_N}` and `\ref{a:stand_triangular}`, so the weighted sum tends to $0$ via
  Proposition `\label{p:aux-1}`(ii) rather than vanishing identically.
-/

public section

open Bornology Filter Set Topology
open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2601_15531

open MonotoneOperator

section MainConvergence

variable {n p m : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma surjective_inclusionInDoubleDual_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let e : H ≃L[ℝ] StrongDual ℝ H := (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv
  let x : H := e.symm (Φ.comp e.toContinuousLinearMap)
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hfe : f = e (e.symm f) := (e.apply_symm_apply f).symm
  conv_lhs => rw [hfe]
  conv_rhs => rw [hfe]
  change (InnerProductSpace.toDual ℝ H (e.symm f)) x =
    (Φ.comp e.toContinuousLinearMap) (e.symm f)
  simp only [InnerProductSpace.toDual_apply_apply]
  rw [real_inner_comm]
  exact DFunLike.congr_fun (e.apply_symm_apply (Φ.comp e.toContinuousLinearMap)) (e.symm f)

private lemma isBounded_range_of_tendsto_conv {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {xBar : E} (hx : Tendsto x atTop (𝓝 xBar)) :
    Bornology.IsBounded (Set.range x) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx 1 zero_lt_one
  let M : ℝ := (Finset.range (N + 1)).sup' (by simp) (fun k ↦ ‖x k‖)
  refine isBounded_iff_forall_norm_le.mpr ⟨max M (‖xBar‖ + 1), ?_⟩
  rintro _ ⟨k, rfl⟩
  rcases le_or_gt k N with hk | hk
  · exact le_max_of_le_left
      (Finset.le_sup' (fun j ↦ ‖x j‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  · have hd : ‖x k - xBar‖ < 1 := dist_eq_norm (x k) xBar ▸ hN k hk.le
    exact le_max_of_le_right (by linarith [norm_le_insert' (x k) xBar])

private lemma tendsto_sum_of_tendsto {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E} {g : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_zero {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using tendsto_sum_of_tendsto s (g := fun _ ↦ 0) hf

private lemma eventually_ge_of_pos_lt_liminf_conv {f : ℕ → ℝ}
    (hlim : (0 : EReal) < Filter.liminf (fun k ↦ ((f k : ℝ) : EReal)) atTop) :
    ∃ δ > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, δ ≤ f k := by
  by_cases htop : Filter.liminf (fun k ↦ ((f k : ℝ) : EReal)) atTop = ⊤
  · refine ⟨1, zero_lt_one, ?_⟩
    have hev : ∀ᶠ k in atTop, ((1 : ℝ) : EReal) < ((f k : ℝ) : EReal) :=
      Filter.eventually_lt_of_lt_liminf (by rw [htop]; exact EReal.coe_lt_top 1)
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev
    exact ⟨k₀, fun k hk ↦ (EReal.coe_lt_coe_iff.mp (hk₀ k hk)).le⟩
  · have hbot : Filter.liminf (fun k ↦ ((f k : ℝ) : EReal)) atTop ≠ ⊥ := by
      intro hb; rw [hb] at hlim; exact not_lt_bot hlim
    set L : ℝ := (Filter.liminf (fun k ↦ ((f k : ℝ) : EReal)) atTop).toReal
    have hL_eq : (L : EReal) = Filter.liminf (fun k ↦ ((f k : ℝ) : EReal)) atTop :=
      EReal.coe_toReal htop hbot
    have hL_pos : 0 < L := by rw [← EReal.coe_lt_coe_iff, hL_eq]; exact hlim
    have hev : ∀ᶠ k in atTop, (((L / 2 : ℝ) : ℝ) : EReal) < ((f k : ℝ) : EReal) :=
      Filter.eventually_lt_of_lt_liminf (by rw [← hL_eq, EReal.coe_lt_coe_iff]; linarith)
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev
    exact ⟨L / 2, half_pos hL_pos, k₀, fun k hk ↦ (EReal.coe_lt_coe_iff.mp (hk₀ k hk)).le⟩

/-- Limit vector $\bar{u}_i = \frac{1}{d_i}\bigl((\mathbf{M}\bar{\mathbf{z}})_i +
\sum_{j < i} N_{ij} \bar{x}\bigr)$ from Proposition `\label{p:aux-2}`(iii). -/
@[expose] noncomputable def auxUbar
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (zBar : PiLp 2 (fun _ : Fin m ↦ X)) (xBar : X) (i : Fin n) : X :=
  (d i)⁻¹ • (kroneckerActLp M zBar i + ∑ j ∈ Finset.Iio i, N i j • xBar)

/-- Definitional unfolding of `auxUbar`. -/
theorem auxUbar_def
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (zBar : PiLp 2 (fun _ : Fin m ↦ X)) (xBar : X) (i : Fin n) :
    auxUbar d M N zBar xBar i =
      (d i)⁻¹ • (kroneckerActLp M zBar i + ∑ j ∈ Finset.Iio i, N i j • xBar) :=
  rfl

/-- Limit vector $\bar{q} \in X^n$ from Proposition `\label{p:aux-2}`(iii). -/
@[expose] noncomputable def auxQbar
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (γBar : ℝ) (zBar : PiLp 2 (fun _ : Fin m ↦ X)) (xBar : X) :
    PiLp 2 (fun _ : Fin n ↦ X) :=
  WithLp.toLp 2 fun i : Fin n ↦
    if (i : ℕ) + 1 < n then (d i / γBar) • (auxUbar d M N zBar xBar i - xBar)
    else xBar

/-- Coordinatewise evaluation of `auxQbar`. -/
theorem auxQbar_apply
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (γBar : ℝ) (zBar : PiLp 2 (fun _ : Fin m ↦ X)) (xBar : X) (i : Fin n) :
    auxQbar d M N γBar zBar xBar i =
      if (i : ℕ) + 1 < n then (d i / γBar) • (auxUbar d M N zBar xBar i - xBar)
      else xBar :=
  rfl

private def extSkewMatrix (n p : ℕ) : Matrix (Fin (n + p)) (Fin (n + p)) ℝ :=
  Matrix.of fun r c : Fin (n + p) ↦
    if (r : ℕ) ≠ n - 1 ∧ (c : ℕ) = n - 1 then -1
    else if (r : ℕ) = n - 1 ∧ (c : ℕ) ≠ n - 1 then 1
    else 0

private lemma transpose_extSkewMatrix (n p : ℕ) :
    (extSkewMatrix n p)ᵀ = -extSkewMatrix n p := by
  ext r c
  simp only [extSkewMatrix, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
  split_ifs <;> first | omega | norm_num

private def extDiagOp (A : Fin n → X → Set X) (B : Fin p → X → X)
    (r : Fin (n + p)) : X → Set X :=
  if h : (r : ℕ) < n then
    if (r : ℕ) + 1 < n then opInv (A ⟨r, h⟩) else A ⟨r, h⟩
  else
    opInv (ofFun (B ⟨(r : ℕ) - n, by omega⟩))

private noncomputable def extOpS (A : Fin n → X → Set X) (B : Fin p → X → X) :
    PiLp 2 (fun _ : Fin (n + p) ↦ X) → Set (PiLp 2 (fun _ : Fin (n + p) ↦ X)) :=
  opAdd (prodOp (extDiagOp A B)) (ofFun (kroneckerActCLM (H := X) (extSkewMatrix n p)))

private lemma isMaximalMonotone_extOpS [CompleteSpace X]
    {A : Fin n → X → Set X} {B : Fin p → X → X} {β : ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j)) :
    IsMaximalMonotone (extOpS A B) := by
  have hdiag : IsMaximalMonotone (prodOp (extDiagOp A B)) := by
    refine IsMaximalMonotone.prodOp fun r ↦ ?_
    dsimp only [extDiagOp]
    split_ifs with h1 h2
    · exact (hA ⟨r, h1⟩).opInv
    · exact hA ⟨r, h1⟩
    · exact (isMaximalMonotone_ofFun_of_isCocoercive (hB _) (inv_pos.mpr hβ)).opInv
  have hskew : ∀ q : PiLp 2 (fun _ : Fin (n + p) ↦ X),
      0 ≤ ⟪q, kroneckerActCLM (H := X) (extSkewMatrix n p) q⟫_ℝ := fun q ↦ by
    rw [real_inner_comm, kroneckerActCLM_apply]
    have hq : ⟪kroneckerActLp (extSkewMatrix n p) q, q⟫_ℝ =
        kroneckerQuadForm (extSkewMatrix n p) (WithLp.ofLp q) := by
      rw [PiLp.inner_apply, kroneckerQuadForm_def]; rfl
    rw [hq, kroneckerQuadForm_eq_zero_of_skew (transpose_extSkewMatrix n p)]
  exact hdiag.add_continuousLinearMap hskew

private lemma isBounded_fbResolvent_seq [CompleteSpace X]
    {d : Fin n → ℝ} (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    {A : Fin n → X → Set X} {B : Fin p → X → X} {β : ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hd_pos : ∀ i, 0 < d i)
    (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    {γ : ℕ → ℝ} {γBar : ℝ} {z : ℕ → PiLp 2 (fun _ : Fin m ↦ X)}
    (hγ_pos : ∀ k, 0 < γ k) (hγBar_pos : 0 < γBar)
    (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hz_bd : Bornology.IsBounded (Set.range z)) :
    Bornology.IsBounded (Set.range fun k ↦ fbResolvent d M N P R A B (γ k) (z k)) := by
  have hB_lip : ∀ j, ∀ x y : X, ‖B j x - B j y‖ ≤ β * ‖x - y‖ := fun j x y ↦ by
    simpa [inv_inv] using (hB j).norm_sub_le (inv_pos.mpr hβ) x y
  have hB_cont : ∀ j, Continuous (B j) :=
    fun j ↦ ((hB j).lipschitzWith (inv_pos.mpr hβ)).continuous
  have hbase_lim : Tendsto (fun k ↦ fbResolvent d M N P R A B (γ k) 0) atTop
      (𝓝 (fbResolvent d M N P R A B γBar 0)) :=
    ((fbResolvent_continuousOn M N P R hA hd_pos hB_cont 0) γBar hγBar_pos).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hγ_lim, Eventually.of_forall hγ_pos⟩)
  obtain ⟨B₀, hB₀⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_tendsto_conv hbase_lim)
  obtain ⟨Bz, hBz⟩ := isBounded_iff_forall_norm_le.mp hz_bd
  obtain ⟨Bγ, hBγ⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_tendsto_conv hγ_lim)
  let γHigh : ℝ := max 1 Bγ
  have hγ_le : ∀ k, γ k ≤ γHigh := fun k ↦ by
    have hb : |γ k| ≤ Bγ := by simpa [Real.norm_eq_abs] using hBγ (γ k) (Set.mem_range_self k)
    exact (le_abs_self _).trans (hb.trans (le_max_right 1 Bγ))
  let Clip : ℝ := Real.sqrt (∑ i : Fin n, (fbResolventLipCoeff d M N P R β γHigh i / d i) ^ 2)
  refine isBounded_iff_forall_norm_le.mpr ⟨max 0 B₀ + Clip * max 0 Bz, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hdiff_sq : ‖fbResolvent d M N P R A B (γ k) (z k) -
      fbResolvent d M N P R A B (γ k) 0‖ ^ 2 ≤ (Clip * ‖z k‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := norm_fbResolvent_sub_le (M := M) (N := N) (P := P) (R := R)
      hA hd_pos hβ.le hB_lip (hγ_pos k) (z k) 0 i
    rw [sub_zero] at hi
    have hmono : fbResolventLipCoeff d M N P R β (γ k) i / d i ≤
        fbResolventLipCoeff d M N P R β γHigh i / d i :=
      div_le_div_of_nonneg_right
        (fbResolventLipCoeff_mono_gamma hd_pos M N P R hβ.le (hγ_pos k).le (hγ_le k) i)
        (hd_pos i).le
    have hcoord : ‖(fbResolvent d M N P R A B (γ k) (z k) -
        fbResolvent d M N P R A B (γ k) 0) i‖ ≤
        (fbResolventLipCoeff d M N P R β γHigh i / d i) * ‖z k‖ :=
      hi.trans (mul_le_mul_of_nonneg_right hmono (norm_nonneg _))
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hcoord 2
  have hdiff_le : ‖fbResolvent d M N P R A B (γ k) (z k) -
      fbResolvent d M N P R A B (γ k) 0‖ ≤ Clip * max 0 Bz := by
    have h1 := le_of_sq_le_sq hdiff_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    exact h1.trans (mul_le_mul_of_nonneg_left
      ((hBz (z k) (Set.mem_range_self k)).trans (le_max_right 0 Bz)) (Real.sqrt_nonneg _))
  have h0_le : ‖fbResolvent d M N P R A B (γ k) 0‖ ≤ max 0 B₀ :=
    (hB₀ _ (Set.mem_range_self k)).trans (le_max_right 0 B₀)
  calc ‖fbResolvent d M N P R A B (γ k) (z k)‖
      ≤ ‖fbResolvent d M N P R A B (γ k) 0‖ +
          ‖fbResolvent d M N P R A B (γ k) (z k) - fbResolvent d M N P R A B (γ k) 0‖ :=
        norm_le_insert' _ _
    _ ≤ max 0 B₀ + Clip * max 0 Bz := add_le_add h0_le hdiff_le

/-- **Proposition `\label{p:aux-2}` (proved unconditionally without requiring $P_{ij} \ge 0$)**:
under the assumptions of Theorem `\label{t:dist-FB-convergence}`, for any relocator family `Q` on
`Γ` with summable Lipschitz excess $\sum_k (L_{\gamma_{k+1} \gets \gamma_k} - 1) < \infty$:
1. $(\mathbf{x}_k)$ is bounded, $\mathbf{x}_{k,i} - \mathbf{x}_{k,j} \to 0$ strongly for all $i, j$,
   and all coordinate sequences $(\mathbf{x}_{k,i})$ share the exact same set of weak cluster
   points;
2. $\mathbf{p}^{\gamma_k}(\mathbf{z}_k) \to 0$ strongly;
3. along any subsequence $\mathbf{x}_{\varphi(k), 0} \rightharpoonup \bar{x}$, the vector
   $\bar{q}$ (`auxQbar`) is a weak subsequential cluster point of
   $(\mathbf{q}^{\gamma_k}(\mathbf{z}_k))$;
4. $(\mathbf{x}_k)$ converges weakly to $(\bar{x}, \dots, \bar{x})$ where
   $\bar{x} = J_{(\bar\gamma / d_0) A_0}(d_0^{-1} (\mathbf{M}\bar{\mathbf{z}})_0) \in
   \mathrm{zer}(\sum_i A_i + \sum_j B_j)$. -/
theorem distFBIter_resolvent_asymptotics [CompleteSpace X]
    (hn : 2 ≤ n)
    {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    (hStand : IsDistFBStand d M N P R)
    {A : Fin n → X → Set X} {B : Fin p → X → X} {β : ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hzer : (zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin p, B j x))).Nonempty)
    {Γ : Set ℝ} (hΓ_pos : ∀ γ ∈ Γ, 0 < γ)
    (hΓ_upper : ∀ γ ∈ Γ, γ * fbCocoConstant P R M β < 2)
    {Q : ℝ → ℝ → PiLp 2 (fun _ : Fin m ↦ X) → PiLp 2 (fun _ : Fin m ↦ X)}
    {L : ℝ → ℝ → ℝ}
    {θ γ lam : ℕ → ℝ} {γBar : ℝ} (z₀ : PiLp 2 (fun _ : Fin m ↦ X))
    {θMin θMax lamMin : ℝ} (hθMin : 0 < θMin)
    (hθ_bounds : ∀ k, θMin ≤ θ k ∧ θ k ≤ θMax)
    (hlamMin : 0 < lamMin) (hlam_ge : ∀ k, lamMin ≤ lam k)
    (hγ_mem : ∀ k, γ k ∈ Γ) (hγBar_mem : γBar ∈ Γ)
    (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hQ : IsFixedPointRelocator Γ (fun δ ↦ fbOp d M N P R A B θMin δ) Q L)
    (hL_sum : Summable (fun k ↦ L (γ (k + 1)) (γ k) - 1))
    (hliminf : (0 : EReal) < Filter.liminf
      (fun k ↦ ((2 - γ k * fbCocoConstant P R M β - 2 * lam k * θ k : ℝ) : EReal)) atTop) :
    have : NeZero n := ⟨by omega⟩
    ∃ zBar : PiLp 2 (fun _ : Fin m ↦ X),
      (∀ θBar > 0, zBar ∈ Function.fixedPoints (fbOp d M N P R A B θBar γBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin m ↦ X))
          (distFBIterZ d M N P R A B Q θ γ lam z₀ k))
        atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin m ↦ X)) zBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin m ↦ X))
          (distFBIterW d M N P R A B Q θ γ lam z₀ k))
        atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin m ↦ X)) zBar)) ∧
      Bornology.IsBounded (Set.range (distFBIterX d M N P R A B Q θ γ lam z₀)) ∧
      (∀ (i j : Fin n) (φ : ℕ → ℕ), StrictMono φ → ∀ w : X,
        Tendsto (fun k ↦ toWeakSpace ℝ X (distFBIterX d M N P R A B Q θ γ lam z₀ (φ k) i))
          atTop (𝓝 (toWeakSpace ℝ X w)) ↔
        Tendsto (fun k ↦ toWeakSpace ℝ X (distFBIterX d M N P R A B Q θ γ lam z₀ (φ k) j))
          atTop (𝓝 (toWeakSpace ℝ X w))) ∧
      Tendsto (fun k ↦ auxP d M N P R A B (γ k)
          (distFBIterZ d M N P R A B Q θ γ lam z₀ k)) atTop (𝓝 0) ∧
      (∀ (φ : ℕ → ℕ), StrictMono φ → ∀ xBar : X,
        Tendsto (fun k ↦ toWeakSpace ℝ X
            (distFBIterX d M N P R A B Q θ γ lam z₀ (φ k) ⟨0, by omega⟩))
          atTop (𝓝 (toWeakSpace ℝ X xBar)) →
        Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
            (auxQ d M N P R A B (γ (φ k)) (distFBIterZ d M N P R A B Q θ γ lam z₀ (φ k))))
          atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
            (auxQbar d M N γBar zBar xBar)))) ∧
      (let xBar := resolvent (A ⟨0, by omega⟩) (γBar / d ⟨0, by omega⟩)
          ((d ⟨0, by omega⟩)⁻¹ • kroneckerActLp M zBar ⟨0, by omega⟩);
        xBar ∈ zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin p, B j x)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
            (distFBIterX d M N P R A B Q θ γ lam z₀ k))
          atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
            (WithLp.toLp 2 fun _ : Fin n ↦ xBar)))) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hd_pos : ∀ i, 0 < d i := hStand.pos_diag hn
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ hΓ_pos (γ k) (hγ_mem k)
  have hγBar_pos : 0 < γBar := hΓ_pos γBar hγBar_mem
  have hB_lip : ∀ j, ∀ x y : X, ‖B j x - B j y‖ ≤ β * ‖x - y‖ := fun j x y ↦ by
    simpa [inv_inv] using (hB j).norm_sub_le (inv_pos.mpr hβ) x y
  obtain ⟨zBar, hzBar_fix, hz_weak, hw_weak, _, hortho⟩ :=
    distFBIter_tendsto_fixedPoint_and_ortho_zero hn hStand hA hβ hB hzer hΓ_pos hΓ_upper
      z₀ hθMin hθ_bounds hlamMin hlam_ge hγ_mem hγBar_mem hγ_lim hQ hL_sum hliminf
  let zSeq := distFBIterZ d M N P R A B Q θ γ lam z₀
  let xSeq := distFBIterX d M N P R A B Q θ γ lam z₀
  have hxSeq_eq : ∀ k, xSeq k = fbResolvent d M N P R A B (γ k) (zSeq k) :=
    fun k ↦ distFBIterX_def d M N P R A B Q θ γ lam z₀ k
  have hz_bd : Bornology.IsBounded (Set.range zSeq) :=
    hz_weak.isBounded_range_of_toWeakSpace
  have hx_bd : Bornology.IsBounded (Set.range xSeq) := by
    have hrew : xSeq = fun k ↦ fbResolvent d M N P R A B (γ k) (zSeq k) := funext hxSeq_eq
    rw [hrew]
    exact isBounded_fbResolvent_seq M N P R hA hd_pos hβ hB hγ_pos hγBar_pos hγ_lim hz_bd
  have hdx_zero : ∀ i j : Fin n, Tendsto (fun k ↦ xSeq k i - xSeq k j) atTop (𝓝 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp only [sub_self, tendsto_const_nhds]
    · let s : Fin n → ℝ := fun t ↦ (if t = i then 1 else 0) - (if t = j then 1 else 0)
      have hs_sum : ∑ t : Fin n, s t = 0 := by simp [s, Finset.sum_sub_distrib]
      have hs_lim := hortho s hs_sum
      refine hs_lim.congr fun k ↦ ?_
      simp [xSeq, s, sub_smul, Finset.sum_sub_distrib, ite_smul]
  have hcluster_same : ∀ (i j : Fin n) (φ : ℕ → ℕ), StrictMono φ → ∀ w : X,
      Tendsto (fun k ↦ toWeakSpace ℝ X (xSeq (φ k) i)) atTop (𝓝 (toWeakSpace ℝ X w)) ↔
      Tendsto (fun k ↦ toWeakSpace ℝ X (xSeq (φ k) j)) atTop (𝓝 (toWeakSpace ℝ X w)) := by
    have hdir : ∀ (i j : Fin n) (φ : ℕ → ℕ), StrictMono φ → ∀ w : X,
        Tendsto (fun k ↦ toWeakSpace ℝ X (xSeq (φ k) i)) atTop (𝓝 (toWeakSpace ℝ X w)) →
        Tendsto (fun k ↦ toWeakSpace ℝ X (xSeq (φ k) j)) atTop (𝓝 (toWeakSpace ℝ X w)) := by
      intro i j φ hφ w hwi
      have hdiff_weak : Tendsto
          (fun k ↦ toWeakSpace ℝ X (xSeq (φ k) i - xSeq (φ k) j))
          atTop (𝓝 (toWeakSpace ℝ X 0)) :=
        ((toWeakSpaceCLM ℝ X).continuous.tendsto 0).comp
          ((hdx_zero i j).comp hφ.tendsto_atTop)
      have heq : (fun k ↦ toWeakSpace ℝ X (xSeq (φ k) j)) =
          fun k ↦ toWeakSpace ℝ X (xSeq (φ k) i) -
            toWeakSpace ℝ X (xSeq (φ k) i - xSeq (φ k) j) := by
        ext k; rw [← map_sub, sub_sub_cancel]
      rw [heq]
      simpa only [map_zero, sub_zero] using hwi.sub hdiff_weak
    exact fun i j φ hφ w ↦ ⟨hdir i j φ hφ w, hdir j i φ hφ w⟩
  have hRx_diff_zero : ∀ (j : Fin p) (i : Fin n),
      Tendsto (fun k ↦ kroneckerActLp R (xSeq k) j - xSeq k i) atTop (𝓝 0) := fun j i ↦ by
    have hR1 : ∑ t : Fin n, R j t = 1 := hStand.sum_row_R j
    have hrew : ∀ k : ℕ, kroneckerActLp R (xSeq k) j - xSeq k i =
        ∑ t : Fin n, R j t • (xSeq k t - xSeq k i) := fun k ↦ by
      rw [kroneckerActLp_apply]
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hR1, one_smul]
    simp_rw [hrew]
    exact tendsto_sum_zero Finset.univ fun t _ ↦ by
      simpa only [smul_zero] using (hdx_zero t i).const_smul (R j t)
  have hDelta_zero : ∀ i : Fin n,
      Tendsto (fun k ↦ auxDelta d M N P R A B (γ k) (zSeq k) i) atTop (𝓝 0) := fun i ↦ by
    have hrew : ∀ k : ℕ, auxDelta d M N P R A B (γ k) (zSeq k) i =
        ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (i : ℕ)),
          P i j • (B j (xSeq k i) - B j (kroneckerActLp R (xSeq k) j)) := fun k ↦ by
      rw [auxDelta_def, ← hxSeq_eq k, auxF_def]
      rw [fbStepP_eq_full (P := P) (R := R) (fun _ _ hij ↦ hStand.eq_zero_P_of_le hij)
        (fun _ _ hjt ↦ hStand.eq_zero_R_of_lt hjt) B (xSeq k) i, kroneckerActLp_apply]
      have hP_sub : ∑ j : Fin p, P i j • B j (kroneckerActLp R (xSeq k) j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (i : ℕ)),
            P i j • B j (kroneckerActLp R (xSeq k) j) := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_).symm
        rw [Finset.mem_filter, not_and, not_lt] at hj
        rw [hStand.eq_zero_P_of_le (hj (Finset.mem_univ j)), zero_smul]
      change (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (i : ℕ)),
          P i j • B j (xSeq k i)) -
        (∑ j : Fin p, P i j • B j (kroneckerActLp R (xSeq k) j)) = _
      rw [hP_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
    simp_rw [hrew]
    exact tendsto_sum_zero _ fun j _ ↦ by
      have hnorm_B : Tendsto
          (fun k ↦ ‖B j (xSeq k i) - B j (kroneckerActLp R (xSeq k) j)‖) atTop (𝓝 0) := by
        have hdiff_n : Tendsto
            (fun k ↦ ‖xSeq k i - kroneckerActLp R (xSeq k) j‖) atTop (𝓝 0) := by
          have h0 := tendsto_zero_iff_norm_tendsto_zero.mp (hRx_diff_zero j i)
          exact h0.congr fun k ↦ norm_sub_rev _ _
        exact squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ hB_lip j _ _)
          (by simpa only [mul_zero] using hdiff_n.const_mul β)
      simpa only [smul_zero] using
        (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_B).const_smul (P i j)
  have hsum_du_dx_zero : Tendsto (fun k ↦ ∑ i : Fin n, (d i / γ k) •
      (auxU d M N P R A B (γ k) (zSeq k) i - xSeq k i)) atTop (𝓝 0) := by
    let sCol : Fin n → ℝ := fun j ↦ (∑ i : Fin n, N i j) - d j
    have hsCol_sum : ∑ j : Fin n, sCol j = 0 := by
      simp only [sCol, Finset.sum_sub_distrib]
      rw [Finset.sum_comm, hStand.sum_N_eq_sum_d, sub_self]
    have hsCol_lim : Tendsto (fun k ↦ ∑ j : Fin n, sCol j • xSeq k j) atTop (𝓝 0) := by
      simpa only [xSeq] using hortho sCol hsCol_sum
    have hid_k : ∀ k : ℕ, ∑ i : Fin n, (d i / γ k) •
        (auxU d M N P R A B (γ k) (zSeq k) i - xSeq k i) =
        (γ k)⁻¹ • ∑ j : Fin n, sCol j • xSeq k j := fun k ↦ by
      have hzero_u := (auxP_mem_auxOpS_and_sum_eq_zero (N := N) (P := P) (R := R) (A := A) (B := B)
        hA hd_pos hStand.ker_transpose (hγ_pos k) (zSeq k)).2
      simp_rw [← hxSeq_eq k] at hzero_u
      have hN_full : ∑ i : Fin n, ∑ j ∈ Finset.Iio i, N i j • xSeq k j =
          ∑ j : Fin n, (∑ i : Fin n, N i j) • xSeq k j := by
        have h1 : ∑ i : Fin n, ∑ j ∈ Finset.Iio i, N i j • xSeq k j =
            ∑ i : Fin n, ∑ j : Fin n, N i j • xSeq k j :=
          Finset.sum_congr rfl fun i _ ↦
            (hStand.strictlyLowerTriangular_N.sum_eq_sum_lt (WithLp.ofLp (xSeq k)) i).symm
        rw [h1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_smul).symm
      have hdu_eq : (γ k)⁻¹ • ∑ i : Fin n, d i • auxU d M N P R A B (γ k) (zSeq k) i =
          (γ k)⁻¹ • ∑ j : Fin n, (∑ i : Fin n, N i j) • xSeq k j := by
        have h := sub_eq_zero.mp hzero_u
        rwa [hN_full] at h
      calc ∑ i : Fin n, (d i / γ k) • (auxU d M N P R A B (γ k) (zSeq k) i - xSeq k i)
          = (γ k)⁻¹ • ∑ i : Fin n, d i • auxU d M N P R A B (γ k) (zSeq k) i -
              (γ k)⁻¹ • ∑ j : Fin n, d j • xSeq k j := by
            simp_rw [div_eq_inv_mul, mul_smul, smul_sub, Finset.sum_sub_distrib,
              ← Finset.smul_sum]
        _ = (γ k)⁻¹ • ∑ j : Fin n, sCol j • xSeq k j := by
            rw [hdu_eq, ← smul_sub, ← Finset.sum_sub_distrib]
            congr 1
            exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
    simp_rw [hid_k]
    simpa only [smul_zero] using (hγ_lim.inv₀ hγBar_pos.ne').smul hsCol_lim
  have hp_zero : Tendsto (fun k ↦ auxP d M N P R A B (γ k) (zSeq k)) atTop (𝓝 0) := by
    let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
    have hcoord : ∀ i : Fin n, Tendsto
        (fun k ↦ (auxP d M N P R A B (γ k) (zSeq k)) i) atTop (𝓝 0) := fun i ↦ by
      simp_rw [auxP_apply, ← hxSeq_eq]
      by_cases hi : (i : ℕ) + 1 < n
      · simp only [hi, ↓reduceIte]
        exact hdx_zero i last
      · simp only [hi, ↓reduceIte]
        have hsplit : ∀ k : ℕ,
            ∑ r : Fin n, ((d r / γ k) •
                (auxU d M N P R A B (γ k) (zSeq k) r - xSeq k r) +
              auxDelta d M N P R A B (γ k) (zSeq k) r) =
            (∑ r : Fin n, (d r / γ k) •
              (auxU d M N P R A B (γ k) (zSeq k) r - xSeq k r)) +
            (∑ r : Fin n, auxDelta d M N P R A B (γ k) (zSeq k) r) :=
          fun _ ↦ Finset.sum_add_distrib
        simp_rw [hsplit]
        have hDsum : Tendsto
            (fun k ↦ ∑ r : Fin n, auxDelta d M N P R A B (γ k) (zSeq k) r) atTop (𝓝 0) :=
          tendsto_sum_zero Finset.univ fun r _ ↦ hDelta_zero r
        simpa only [add_zero] using hsum_du_dx_zero.add hDsum
    have hpi : Tendsto (fun k (i : Fin n) ↦ (auxP d M N P R A B (γ k) (zSeq k)) i)
        atTop (𝓝 0) := tendsto_pi_nhds.mpr hcoord
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ X)).symm.continuous.tendsto 0).comp
      hpi
  have hMz_weak : ∀ i : Fin n, Tendsto
      (fun k ↦ toWeakSpace ℝ X (kroneckerActLp M (zSeq k) i))
      atTop (𝓝 (toWeakSpace ℝ X (kroneckerActLp M zBar i))) := fun i ↦
    (tendsto_toWeakSpace_piLp_iff.mp (tendsto_toWeakSpace_kroneckerActLp M hz_weak)) i
  have hu_weak_subseq : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ xBar : X,
      Tendsto (fun k ↦ toWeakSpace ℝ X (xSeq (φ k) ⟨0, by omega⟩))
        atTop (𝓝 (toWeakSpace ℝ X xBar)) →
      ∀ i : Fin n, Tendsto
        (fun k ↦ toWeakSpace ℝ X (auxU d M N P R A B (γ (φ k)) (zSeq (φ k)) i))
        atTop (𝓝 (toWeakSpace ℝ X (auxUbar d M N zBar xBar i))) := by
    intro φ hφ xBar hx0 i
    have hxi : ∀ j : Fin n, Tendsto (fun k ↦ toWeakSpace ℝ X (xSeq (φ k) j))
        atTop (𝓝 (toWeakSpace ℝ X xBar)) :=
      fun j ↦ (hcluster_same ⟨0, by omega⟩ j φ hφ xBar).mp hx0
    have hN_weak : Tendsto
        (fun k ↦ toWeakSpace ℝ X (∑ j ∈ Finset.Iio i, N i j • xSeq (φ k) j))
        atTop (𝓝 (toWeakSpace ℝ X (∑ j ∈ Finset.Iio i, N i j • xBar))) := by
      simp_rw [map_sum, map_smul]
      exact tendsto_sum_of_tendsto (Finset.Iio i) fun j _ ↦ (hxi j).const_smul (N i j)
    have hsum_weak := ((hMz_weak i).comp hφ.tendsto_atTop).add hN_weak
    have hscale := hsum_weak.const_smul (d i)⁻¹
    rw [auxUbar_def, map_smul, map_add]
    refine hscale.congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [auxU_def, ← hxSeq_eq (φ k), map_smul, map_add]
  have hQ_cluster : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ xBar : X,
      Tendsto (fun k ↦ toWeakSpace ℝ X (xSeq (φ k) ⟨0, by omega⟩))
        atTop (𝓝 (toWeakSpace ℝ X xBar)) →
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
          (auxQ d M N P R A B (γ (φ k)) (zSeq (φ k))))
        atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
          (auxQbar d M N γBar zBar xBar))) := by
    intro φ hφ xBar hx0
    rw [tendsto_toWeakSpace_piLp_iff]
    intro i
    simp_rw [auxQ_apply, auxQbar_apply, ← hxSeq_eq]
    by_cases hi : (i : ℕ) + 1 < n
    · simp only [hi, ↓reduceIte]
      have hxi : Tendsto (fun k ↦ toWeakSpace ℝ X (xSeq (φ k) i))
          atTop (𝓝 (toWeakSpace ℝ X xBar)) :=
        (hcluster_same ⟨0, by omega⟩ i φ hφ xBar).mp hx0
      have hui := hu_weak_subseq φ hφ xBar hx0 i
      have hdiff_u : Tendsto
          (fun k ↦ toWeakSpace ℝ X
            (auxU d M N P R A B (γ (φ k)) (zSeq (φ k)) i - xSeq (φ k) i))
          atTop (𝓝 (toWeakSpace ℝ X (auxUbar d M N zBar xBar i - xBar))) := by
        simpa only [map_sub] using hui.sub hxi
      have hcoef_lim : Tendsto (fun k ↦ d i / γ (φ k) - d i / γBar) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k ↦ d i / γ (φ k)) atTop (𝓝 (d i / γBar)) :=
          tendsto_const_nhds.div (hγ_lim.comp hφ.tendsto_atTop) hγBar_pos.ne'
        simpa only [sub_self] using h1.sub_const (d i / γBar)
      have hux_bd : Bornology.IsBounded
          (Set.range fun k ↦ auxU d M N P R A B (γ (φ k)) (zSeq (φ k)) i - xSeq (φ k) i) :=
        hdiff_u.isBounded_range_of_toWeakSpace
      obtain ⟨Cu, hCu⟩ := isBounded_iff_forall_norm_le.mp hux_bd
      have hrem_strong : Tendsto (fun k ↦
          (d i / γ (φ k) - d i / γBar) •
            (auxU d M N P R A B (γ (φ k)) (zSeq (φ k)) i - xSeq (φ k) i) +
          auxDelta d M N P R A B (γ (φ k)) (zSeq (φ k)) i) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k ↦ (d i / γ (φ k) - d i / γBar) •
            (auxU d M N P R A B (γ (φ k)) (zSeq (φ k)) i - xSeq (φ k) i)) atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
            squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
              (by simpa only [zero_mul] using
                (tendsto_zero_iff_norm_tendsto_zero.mp hcoef_lim).mul_const (max 0 Cu))
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            ((hCu _ (Set.mem_range_self k)).trans (le_max_right 0 Cu)) (abs_nonneg _)
        have h2 : Tendsto (fun k ↦ auxDelta d M N P R A B (γ (φ k)) (zSeq (φ k)) i)
            atTop (𝓝 0) :=
          ((hDelta_zero i).comp hφ.tendsto_atTop).congr fun _ ↦ rfl
        simpa only [add_zero] using h1.add h2
      have hrem_weak := ((toWeakSpaceCLM ℝ X).continuous.tendsto 0).comp hrem_strong
      have hbase_weak : Tendsto (fun k ↦ toWeakSpace ℝ X
            ((d i / γBar) • (auxU d M N P R A B (γ (φ k)) (zSeq (φ k)) i - xSeq (φ k) i)))
          atTop (𝓝 (toWeakSpace ℝ X ((d i / γBar) • (auxUbar d M N zBar xBar i - xBar)))) := by
        simpa only [map_smul] using hdiff_u.const_smul (d i / γBar)
      have htot := hbase_weak.add hrem_weak
      rw [map_zero, add_zero] at htot
      refine htot.congr fun k ↦ ?_
      change toWeakSpace ℝ X
          ((d i / γBar) • (auxU d M N P R A B (γ (φ k)) (zSeq (φ k)) i - xSeq (φ k) i)) +
        toWeakSpace ℝ X
          ((d i / γ (φ k) - d i / γBar) •
            (auxU d M N P R A B (γ (φ k)) (zSeq (φ k)) i - xSeq (φ k) i) +
            auxDelta d M N P R A B (γ (φ k)) (zSeq (φ k)) i) = _
      rw [← map_add]
      congr 1
      module
    · simp only [hi, ↓reduceIte]
      exact (hcluster_same ⟨0, by omega⟩ i φ hφ xBar).mp hx0
  let xTarget : X := resolvent (A ⟨0, by omega⟩) (γBar / d ⟨0, by omega⟩)
    ((d ⟨0, by omega⟩)⁻¹ • kroneckerActLp M zBar ⟨0, by omega⟩)
  have hcluster_id : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ w : X,
      Tendsto (fun k ↦ toWeakSpace ℝ X (xSeq (φ k) ⟨0, by omega⟩))
        atTop (𝓝 (toWeakSpace ℝ X w)) →
      w = xTarget ∧
        w ∈ zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin p, B j x)) := by
    intro φ hφ w hw0
    have hwi : ∀ i : Fin n, Tendsto (fun k ↦ toWeakSpace ℝ X (xSeq (φ k) i))
        atTop (𝓝 (toWeakSpace ℝ X w)) :=
      fun i ↦ (hcluster_same ⟨0, by omega⟩ i φ hφ w).mp hw0
    let vRaw : ℕ → Fin n → X := fun k i ↦
      (d i / γ k) • (auxU d M N P R A B (γ k) (zSeq k) i - xSeq k i) -
        fbStepP P R B i (WithLp.ofLp (xSeq k))
    have hvRaw_mem : ∀ k (i : Fin n), vRaw k i ∈ A i (xSeq k i) := fun k i ↦ by
      have hres := fbResolvent_apply d M N P R A B (γ k) (zSeq k) i
      rw [fbResolventStep_def, ← hxSeq_eq k] at hres
      have hmemA := (hA i).sub_resolvent_mem (div_pos (hγ_pos k) (hd_pos i))
        ((d i)⁻¹ • (kroneckerActLp M (zSeq k) i +
          ∑ j ∈ Finset.Iio i, N i j • xSeq k j -
          γ k • fbStepP P R B i (WithLp.ofLp (xSeq k))))
      rw [← hres] at hmemA
      have hrew : (γ k / d i)⁻¹ • ((d i)⁻¹ • (kroneckerActLp M (zSeq k) i +
            ∑ j ∈ Finset.Iio i, N i j • xSeq k j -
            γ k • fbStepP P R B i (WithLp.ofLp (xSeq k))) - xSeq k i) = vRaw k i := by
        dsimp only [vRaw]
        rw [auxU_def, ← hxSeq_eq k]
        have hinv : (γ k / d i)⁻¹ = d i / γ k := inv_div (γ k) (d i)
        have hmul : (d i / γ k) * (γ k / d i) = 1 :=
          by field_simp [(hγ_pos k).ne', (hd_pos i).ne']
        have h1 : (d i)⁻¹ • (kroneckerActLp M (zSeq k) i +
              ∑ j ∈ Finset.Iio i, N i j • xSeq k j -
              γ k • fbStepP P R B i (WithLp.ofLp (xSeq k))) =
            (d i)⁻¹ • (kroneckerActLp M (zSeq k) i +
              ∑ j ∈ Finset.Iio i, N i j • xSeq k j) -
              (γ k / d i) • fbStepP P R B i (WithLp.ofLp (xSeq k)) := by
          rw [smul_sub, smul_smul, div_eq_inv_mul]
        rw [h1, hinv]
        calc (d i / γ k) • (((d i)⁻¹ • (kroneckerActLp M (zSeq k) i +
                ∑ j ∈ Finset.Iio i, N i j • xSeq k j) -
                (γ k / d i) • fbStepP P R B i (WithLp.ofLp (xSeq k))) - xSeq k i)
            = (d i / γ k) • (((d i)⁻¹ • (kroneckerActLp M (zSeq k) i +
                ∑ j ∈ Finset.Iio i, N i j • xSeq k j) - xSeq k i) -
                (γ k / d i) • fbStepP P R B i (WithLp.ofLp (xSeq k))) := by
              congr 1; abel
          _ = _ := by rw [smul_sub, smul_smul, hmul, one_smul]
      rwa [hrew] at hmemA
    let qExt : ℕ → PiLp 2 (fun _ : Fin (n + p) ↦ X) := fun k ↦
      WithLp.toLp 2 fun r : Fin (n + p) ↦
        if h : (r : ℕ) < n then
          if (r : ℕ) + 1 < n then vRaw k ⟨r, h⟩ else xSeq k ⟨r, h⟩
        else
          B ⟨(r : ℕ) - n, by omega⟩ (kroneckerActLp R (xSeq k) ⟨(r : ℕ) - n, by omega⟩)
    let wDiagExt : ℕ → PiLp 2 (fun _ : Fin (n + p) ↦ X) := fun k ↦
      WithLp.toLp 2 fun r : Fin (n + p) ↦
        if h : (r : ℕ) < n then
          if (r : ℕ) + 1 < n then xSeq k ⟨r, h⟩ else vRaw k ⟨r, h⟩
        else
          kroneckerActLp R (xSeq k) ⟨(r : ℕ) - n, by omega⟩
    let pExt : ℕ → PiLp 2 (fun _ : Fin (n + p) ↦ X) := fun k ↦
      wDiagExt k + kroneckerActCLM (H := X) (extSkewMatrix n p) (qExt k)
    have hpExt_mem : ∀ k, pExt k ∈ extOpS A B (qExt k) := fun k ↦ by
      refine ⟨wDiagExt k, fun r ↦ ?_, _, rfl, rfl⟩
      dsimp only [wDiagExt, qExt, extDiagOp]
      split_ifs with h1 h2
      · rw [mem_opInv_iff]; exact hvRaw_mem k ⟨r, h1⟩
      · exact hvRaw_mem k ⟨r, h1⟩
      · rw [mem_opInv_iff, mem_ofFun_iff]
    let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
    have hpExt_zero : Tendsto pExt atTop (𝓝 0) := by
      have hcoord : ∀ r : Fin (n + p), Tendsto (fun k ↦ pExt k r) atTop (𝓝 0) := fun r ↦ by
        have hval : ∀ k : ℕ, pExt k r =
            if h : (r : ℕ) < n then
              if (r : ℕ) + 1 < n then xSeq k ⟨r, h⟩ - xSeq k last
              else ∑ i : Fin n, (d i / γ k) •
                (auxU d M N P R A B (γ k) (zSeq k) i - xSeq k i)
            else
              kroneckerActLp R (xSeq k) ⟨(r : ℕ) - n, by omega⟩ - xSeq k last := fun k ↦ by
          dsimp only [pExt, wDiagExt, qExt]
          rw [PiLp.add_apply, kroneckerActCLM_apply, kroneckerActLp_apply]
          let rLast : Fin (n + p) := ⟨n - 1, by omega⟩
          by_cases h1 : (r : ℕ) < n
          · by_cases h2 : (r : ℕ) + 1 < n
            · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
              have hskew : ∑ c : Fin (n + p), extSkewMatrix n p r c •
                  (if hc1 : (c : ℕ) < n then
                    if (c : ℕ) + 1 < n then vRaw k ⟨c, hc1⟩ else xSeq k ⟨c, hc1⟩
                  else B ⟨(c : ℕ) - n, by omega⟩
                    (kroneckerActLp R (xSeq k) ⟨(c : ℕ) - n, by omega⟩)) = -xSeq k last := by
                rw [Finset.sum_eq_single rLast]
                · have hr_ne : (r : ℕ) ≠ n - 1 := by omega
                  have hrl1 : (rLast : ℕ) < n := by dsimp [rLast]; omega
                  have hrl2 : ¬ ((rLast : ℕ) + 1 < n) := by dsimp [rLast]; omega
                  simp [extSkewMatrix, hr_ne, rLast, hrl1, hrl2, last]
                · intro c _ hcl
                  have hc_ne : (c : ℕ) ≠ n - 1 :=
                    fun heq ↦ hcl (Fin.ext (by dsimp [rLast]; omega))
                  have hr_ne : (r : ℕ) ≠ n - 1 := by omega
                  simp [extSkewMatrix, hr_ne, hc_ne]
                · intro habs; exact absurd (Finset.mem_univ rLast) habs
              rw [hskew, ← sub_eq_add_neg]
            · have hr_eq : (r : ℕ) = n - 1 := by omega
              simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
              have hskew : ∑ c : Fin (n + p), extSkewMatrix n p r c •
                  (if hc1 : (c : ℕ) < n then
                    if (c : ℕ) + 1 < n then vRaw k ⟨c, hc1⟩ else xSeq k ⟨c, hc1⟩
                  else B ⟨(c : ℕ) - n, by omega⟩
                    (kroneckerActLp R (xSeq k) ⟨(c : ℕ) - n, by omega⟩)) =
                  (∑ i ∈ Finset.univ.erase last, vRaw k i) +
                    ∑ j : Fin p, B j (kroneckerActLp R (xSeq k) j) := by
                have hsplit_fin : ∑ c : Fin (n + p), extSkewMatrix n p r c •
                    (if hc1 : (c : ℕ) < n then
                      if (c : ℕ) + 1 < n then vRaw k ⟨c, hc1⟩ else xSeq k ⟨c, hc1⟩
                    else B ⟨(c : ℕ) - n, by omega⟩
                      (kroneckerActLp R (xSeq k) ⟨(c : ℕ) - n, by omega⟩)) =
                    (∑ i : Fin n, extSkewMatrix n p r (Fin.castAdd p i) •
                      (if (i : ℕ) + 1 < n then vRaw k i else xSeq k i)) +
                    (∑ j : Fin p, extSkewMatrix n p r (Fin.natAdd n j) •
                      B j (kroneckerActLp R (xSeq k) j)) := by
                  rw [Fin.sum_univ_add]
                  congr 1
                  · refine Finset.sum_congr rfl fun i _ ↦ ?_
                    simp [Fin.castAdd]
                  · refine Finset.sum_congr rfl fun j _ ↦ ?_
                    simp [Fin.natAdd]
                rw [hsplit_fin]
                congr 1
                · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
                  have hl0 : extSkewMatrix n p r (Fin.castAdd p last) •
                      (if (last : ℕ) + 1 < n then vRaw k last else xSeq k last) = 0 := by
                    simp [extSkewMatrix, hr_eq, last]
                  rw [hl0, zero_add]
                  refine Finset.sum_congr rfl fun i hi ↦ ?_
                  have hi_ne : i ≠ last := Finset.ne_of_mem_erase hi
                  have hi_lt : (i : ℕ) + 1 < n := by
                    have := i.isLt
                    have hv : (i : ℕ) ≠ n - 1 := fun h ↦ hi_ne (Fin.ext h)
                    omega
                  have hci : (i : ℕ) ≠ n - 1 := by omega
                  simp [extSkewMatrix, hr_eq, hci, hi_lt]
                · refine Finset.sum_congr rfl fun j _ ↦ ?_
                  have hcj : n + (j : ℕ) ≠ n - 1 := by omega
                  simp [extSkewMatrix, hr_eq, hcj]
              rw [hskew]
              have hhr : (⟨(r : ℕ), h1⟩ : Fin n) = last := Fin.ext hr_eq
              rw [hhr, ← add_assoc, Finset.add_sum_erase _ _ (Finset.mem_univ last)]
              have hv_sum : ∑ i : Fin n, vRaw k i =
                  (∑ i : Fin n, (d i / γ k) •
                    (auxU d M N P R A B (γ k) (zSeq k) i - xSeq k i)) -
                  ∑ j : Fin p, B j (kroneckerActLp R (xSeq k) j) := by
                dsimp only [vRaw]
                rw [Finset.sum_sub_distrib]
                congr 1
                have hfb : ∑ i : Fin n, fbStepP P R B i (WithLp.ofLp (xSeq k)) =
                    ∑ i : Fin n, ∑ j : Fin p,
                      P i j • B j (kroneckerActLp R (xSeq k) j) := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [fbStepP_eq_full (P := P) (R := R) (fun _ _ hij ↦ hStand.eq_zero_P_of_le hij)
                    (fun _ _ hjt ↦ hStand.eq_zero_R_of_lt hjt) B (xSeq k) i,
                    kroneckerActLp_apply]
                rw [hfb, Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [← Finset.sum_smul, hStand.sum_col_P j, one_smul]
              rw [hv_sum, sub_add_cancel]
          · simp only [h1, ↓reduceDIte]
            have hskew : ∑ c : Fin (n + p), extSkewMatrix n p r c •
                (if hc1 : (c : ℕ) < n then
                  if (c : ℕ) + 1 < n then vRaw k ⟨c, hc1⟩ else xSeq k ⟨c, hc1⟩
                else B ⟨(c : ℕ) - n, by omega⟩
                  (kroneckerActLp R (xSeq k) ⟨(c : ℕ) - n, by omega⟩)) = -xSeq k last := by
              rw [Finset.sum_eq_single rLast]
              · have hr_ne : (r : ℕ) ≠ n - 1 := by omega
                have hrl1 : (rLast : ℕ) < n := by dsimp [rLast]; omega
                have hrl2 : ¬ ((rLast : ℕ) + 1 < n) := by dsimp [rLast]; omega
                simp [extSkewMatrix, hr_ne, rLast, hrl1, hrl2, last]
              · intro c _ hcl
                have hc_ne : (c : ℕ) ≠ n - 1 :=
                  fun heq ↦ hcl (Fin.ext (by dsimp [rLast]; omega))
                have hr_ne : (r : ℕ) ≠ n - 1 := by omega
                simp [extSkewMatrix, hr_ne, hc_ne]
              · intro habs; exact absurd (Finset.mem_univ rLast) habs
            rw [hskew, ← sub_eq_add_neg]
        simp_rw [hval]
        split_ifs with h1 h2
        · exact hdx_zero ⟨r, h1⟩ last
        · exact hsum_du_dx_zero
        · exact hRx_diff_zero ⟨(r : ℕ) - n, by omega⟩ last
      have hpi : Tendsto (fun k r ↦ pExt k r) atTop (𝓝 0) := tendsto_pi_nhds.mpr hcoord
      exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + p) ↦ X)).symm.continuous.tendsto
        0).comp hpi
    have hqExt_bd : Bornology.IsBounded (Set.range fun k ↦ qExt (φ k)) := by
      obtain ⟨Cx, hCx⟩ := isBounded_iff_forall_norm_le.mp hx_bd
      have hcoord_bd : ∀ r : Fin (n + p),
          Bornology.IsBounded (Set.range fun k ↦ qExt (φ k) r) := fun r ↦ by
        dsimp only [qExt]
        by_cases h1 : (r : ℕ) < n
        · by_cases h2 : (r : ℕ) + 1 < n
          · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
            let i : Fin n := ⟨r, h1⟩
            have hu_bd : Bornology.IsBounded
                (Set.range fun k ↦ auxU d M N P R A B (γ (φ k)) (zSeq (φ k)) i) :=
              (hu_weak_subseq φ hφ w hw0 i).isBounded_range_of_toWeakSpace
            have hdu_bd : Bornology.IsBounded (Set.range fun k ↦
                (d i / γ (φ k)) •
                  (auxU d M N P R A B (γ (φ k)) (zSeq (φ k)) i - xSeq (φ k) i)) := by
              obtain ⟨Cu, hCu⟩ := isBounded_iff_forall_norm_le.mp hu_bd
              have hγinv_bd : Bornology.IsBounded (Set.range fun k ↦ d i / γ (φ k)) := by
                have ht : Tendsto (fun k ↦ d i / γ (φ k)) atTop (𝓝 (d i / γBar)) :=
                  tendsto_const_nhds.div (hγ_lim.comp hφ.tendsto_atTop) hγBar_pos.ne'
                exact isBounded_range_of_tendsto_conv ht
              obtain ⟨Cg, hCg⟩ := isBounded_iff_forall_norm_le.mp hγinv_bd
              refine isBounded_iff_forall_norm_le.mpr ⟨max 0 Cg * (max 0 Cu + max 0 Cx), ?_⟩
              rintro _ ⟨k, rfl⟩
              rw [norm_smul, Real.norm_eq_abs]
              have hg : |d i / γ (φ k)| ≤ max 0 Cg := by
                have h := hCg (d i / γ (φ k)) (Set.mem_range_self k)
                rw [Real.norm_eq_abs] at h
                exact h.trans (le_max_right 0 Cg)
              have hxik : ‖xSeq (φ k) i‖ ≤ max 0 Cx :=
                (PiLp.norm_apply_le (xSeq (φ k)) i).trans
                  ((hCx _ (Set.mem_range_self (φ k))).trans (le_max_right 0 Cx))
              have huik : ‖auxU d M N P R A B (γ (φ k)) (zSeq (φ k)) i‖ ≤ max 0 Cu :=
                (hCu _ (Set.mem_range_self k)).trans (le_max_right 0 Cu)
              exact mul_le_mul hg ((norm_sub_le _ _).trans (add_le_add huik hxik))
                (norm_nonneg _) (le_max_left 0 Cg)
            have hfb_bd : Bornology.IsBounded
                (Set.range fun k ↦ fbStepP P R B i (WithLp.ofLp (xSeq (φ k)))) := by
              refine isBounded_iff_forall_norm_le.mpr
                ⟨∑ j : Fin p, |P i j| *
                  (‖B j 0‖ + β * ‖kroneckerActCLM (H := X) R‖ * max 0 Cx), ?_⟩
              rintro _ ⟨k, rfl⟩
              change ‖fbStepP P R B i (WithLp.ofLp (xSeq (φ k)))‖ ≤ _
              rw [fbStepP_eq_full (P := P) (R := R) (fun _ _ hij ↦ hStand.eq_zero_P_of_le hij)
                (fun _ _ hjt ↦ hStand.eq_zero_R_of_lt hjt) B
                (xSeq (φ k)) i, kroneckerActLp_apply]
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              rw [norm_smul, Real.norm_eq_abs]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hRx_le : ‖kroneckerActLp R (xSeq (φ k)) j‖ ≤
                  ‖kroneckerActCLM (H := X) R‖ * max 0 Cx :=
                (PiLp.norm_apply_le (kroneckerActLp R (xSeq (φ k))) j).trans <|
                  ((kroneckerActCLM (H := X) R).le_opNorm (xSeq (φ k))).trans <|
                    mul_le_mul_of_nonneg_left
                      ((hCx _ (Set.mem_range_self (φ k))).trans (le_max_right 0 Cx))
                      (norm_nonneg _)
              calc ‖B j (kroneckerActLp R (xSeq (φ k)) j)‖
                  ≤ ‖B j 0‖ + ‖B j (kroneckerActLp R (xSeq (φ k)) j) - B j 0‖ :=
                    norm_le_insert' _ _
                _ ≤ ‖B j 0‖ + β * ‖kroneckerActLp R (xSeq (φ k)) j - 0‖ :=
                    add_le_add_right (hB_lip j _ 0) _
                _ ≤ ‖B j 0‖ + β * (‖kroneckerActCLM (H := X) R‖ * max 0 Cx) := by
                    rw [sub_zero]
                    exact add_le_add_right (mul_le_mul_of_nonneg_left hRx_le hβ.le) _
                _ = ‖B j 0‖ + β * ‖kroneckerActCLM (H := X) R‖ * max 0 Cx := by ring
            obtain ⟨C1, hC1⟩ := isBounded_iff_forall_norm_le.mp hdu_bd
            obtain ⟨C2, hC2⟩ := isBounded_iff_forall_norm_le.mp hfb_bd
            refine isBounded_iff_forall_norm_le.mpr ⟨C1 + C2, ?_⟩
            rintro _ ⟨k, rfl⟩
            exact (norm_sub_le _ _).trans
              (add_le_add (hC1 _ (Set.mem_range_self k)) (hC2 _ (Set.mem_range_self k)))
          · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
            refine isBounded_iff_forall_norm_le.mpr ⟨Cx, ?_⟩
            rintro _ ⟨k, rfl⟩
            exact (PiLp.norm_apply_le (xSeq (φ k)) ⟨r, h1⟩).trans
              (hCx _ (Set.mem_range_self (φ k)))
        · simp only [h1, ↓reduceDIte]
          let j : Fin p := ⟨(r : ℕ) - n, by omega⟩
          refine isBounded_iff_forall_norm_le.mpr
            ⟨‖B j 0‖ + β * ‖kroneckerActCLM (H := X) R‖ * max 0 Cx, ?_⟩
          rintro _ ⟨k, rfl⟩
          have hRx_le : ‖kroneckerActLp R (xSeq (φ k)) j‖ ≤
              ‖kroneckerActCLM (H := X) R‖ * max 0 Cx :=
            (PiLp.norm_apply_le (kroneckerActLp R (xSeq (φ k))) j).trans <|
              ((kroneckerActCLM (H := X) R).le_opNorm (xSeq (φ k))).trans <|
                mul_le_mul_of_nonneg_left
                  ((hCx _ (Set.mem_range_self (φ k))).trans (le_max_right 0 Cx)) (norm_nonneg _)
          calc ‖B j (kroneckerActLp R (xSeq (φ k)) j)‖
              ≤ ‖B j 0‖ + ‖B j (kroneckerActLp R (xSeq (φ k)) j) - B j 0‖ := norm_le_insert' _ _
            _ ≤ ‖B j 0‖ + β * ‖kroneckerActLp R (xSeq (φ k)) j - 0‖ :=
                add_le_add_right (hB_lip j _ 0) _
            _ ≤ ‖B j 0‖ + β * (‖kroneckerActCLM (H := X) R‖ * max 0 Cx) := by
                rw [sub_zero]; exact add_le_add_right (mul_le_mul_of_nonneg_left hRx_le hβ.le) _
            _ = _ := by ring
      choose Ccoord hCcoord using fun r ↦ isBounded_iff_forall_norm_le.mp (hcoord_bd r)
      refine isBounded_iff_forall_norm_le.mpr
        ⟨Real.sqrt (∑ r : Fin (n + p), max 0 (Ccoord r) ^ 2), ?_⟩
      rintro _ ⟨k, rfl⟩
      have hsq : ‖qExt (φ k)‖ ^ 2 ≤ ∑ r : Fin (n + p), max 0 (Ccoord r) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_le_sum fun r _ ↦ pow_le_pow_left₀ (norm_nonneg _)
          ((hCcoord r _ (Set.mem_range_self k)).trans (le_max_right 0 (Ccoord r))) 2
      exact Real.le_sqrt_of_sq_le hsq
    have hrefl_ext : Function.Surjective
        (NormedSpace.inclusionInDoubleDual ℝ (PiLp 2 (fun _ : Fin (n + p) ↦ X))) :=
      surjective_inclusionInDoubleDual_hilbert
    have hcomp_ext : IsCompact (closure
        (toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n + p) ↦ X)) '' Set.range (fun k ↦ qExt (φ k)))) :=
      TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl_ext hqExt_bd
    obtain ⟨qStar, ψ, hψ, hq_sub⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp_ext fun k ↦ Set.mem_range_self k
    have hzero_ext : (0 : PiLp 2 (fun _ : Fin (n + p) ↦ X)) ∈ extOpS A B qStar :=
      (isMaximalMonotone_extOpS hA hβ hB).mem_of_tendsto_toWeakSpace_of_tendsto
        hq_sub (hpExt_zero.comp (hφ.comp hψ).tendsto_atTop)
        (fun k ↦ hpExt_mem (φ (ψ k)))
    have hq_coord := tendsto_toWeakSpace_piLp_iff.mp hq_sub
    let rLast : Fin (n + p) := ⟨n - 1, by omega⟩
    have hqStar_last : qStar rLast = w := by
      have hrl1 : (rLast : ℕ) < n := by dsimp [rLast]; omega
      have hrl2 : ¬ ((rLast : ℕ) + 1 < n) := by dsimp [rLast]; omega
      have h1 := hq_coord rLast
      have h2 : Tendsto (fun k ↦ toWeakSpace ℝ X (qExt (φ (ψ k)) rLast))
          atTop (𝓝 (toWeakSpace ℝ X w)) :=
        ((hwi last).comp hψ.tendsto_atTop).congr fun k ↦ by
          change toWeakSpace ℝ X ((xSeq (φ (ψ k))).ofLp last) =
            toWeakSpace ℝ X ((qExt (φ (ψ k))).ofLp rLast)
          dsimp only [qExt]
          simp only [hrl1, hrl2, ↓reduceDIte, ↓reduceIte]
          rfl
      exact (toWeakSpace ℝ X).injective (tendsto_nhds_unique h1 h2)
    obtain ⟨wDiagStar, hwDiagStar, _, rfl, hsum0⟩ := hzero_ext
    have hwDiag_eq : wDiagStar = -kroneckerActCLM (H := X) (extSkewMatrix n p) qStar :=
      eq_neg_of_add_eq_zero_left hsum0
    have hB_mem : ∀ j : Fin p, qStar (Fin.natAdd n j) = B j w := fun j ↦ by
      have hmem_j := hwDiagStar (Fin.natAdd n j)
      have hnj : ¬ ((Fin.natAdd n j : ℕ) < n) := by simp [Fin.natAdd]
      have hdiag_j : extDiagOp A B (Fin.natAdd n j) = opInv (ofFun (B j)) := by
        dsimp only [extDiagOp]
        simp only [hnj, ↓reduceDIte]
        have hj_eq : (⟨(Fin.natAdd n j : ℕ) - n, by omega⟩ : Fin p) = j :=
          Fin.ext (by simp [Fin.natAdd])
        rw [hj_eq]
      rw [hdiag_j, mem_opInv_iff, mem_ofFun_iff] at hmem_j
      have hcj : n + (j : ℕ) ≠ n - 1 := by omega
      have hw_j : wDiagStar (Fin.natAdd n j) = w := by
        rw [hwDiag_eq, PiLp.neg_apply, kroneckerActCLM_apply, kroneckerActLp_apply,
          Finset.sum_eq_single rLast]
        · simp [extSkewMatrix, hcj, rLast, hqStar_last]
        · intro c _ hcl
          have hc_ne : (c : ℕ) ≠ n - 1 := fun heq ↦ hcl (Fin.ext (by dsimp [rLast]; omega))
          have hentry : extSkewMatrix n p (Fin.natAdd n j) c = 0 := by
            simp [extSkewMatrix, hcj, hc_ne]
          rw [hentry, zero_smul]
        · intro habs; exact absurd (Finset.mem_univ rLast) habs
      rw [hw_j] at hmem_j
      exact hmem_j
    have hA_mem : ∀ i : Fin n,
        (if (i : ℕ) + 1 < n then qStar (Fin.castAdd p i)
          else -(∑ i' ∈ Finset.univ.erase last, qStar (Fin.castAdd p i') +
            ∑ j : Fin p, B j w)) ∈ A i w := fun i ↦ by
      by_cases hi : (i : ℕ) + 1 < n
      · simp only [hi, ↓reduceIte]
        have hmem_i := hwDiagStar (Fin.castAdd p i)
        have hci1 : (Fin.castAdd p i : ℕ) < n := i.isLt
        have hci2 : (Fin.castAdd p i : ℕ) + 1 < n := hi
        have hdiag_i : extDiagOp A B (Fin.castAdd p i) = opInv (A i) := by
          dsimp only [extDiagOp]; simp only [hci1, hci2, ↓reduceDIte, ↓reduceIte]; rfl
        rw [hdiag_i, mem_opInv_iff] at hmem_i
        have hci_ne : (i : ℕ) ≠ n - 1 := by omega
        have hw_i : wDiagStar (Fin.castAdd p i) = w := by
          rw [hwDiag_eq, PiLp.neg_apply, kroneckerActCLM_apply, kroneckerActLp_apply,
            Finset.sum_eq_single rLast]
          · simp [extSkewMatrix, hci_ne, rLast, hqStar_last]
          · intro c _ hcl
            have hc_ne : (c : ℕ) ≠ n - 1 := fun heq ↦ hcl (Fin.ext (by dsimp [rLast]; omega))
            have hentry : extSkewMatrix n p (Fin.castAdd p i) c = 0 := by
              simp [extSkewMatrix, hci_ne, hc_ne]
            rw [hentry, zero_smul]
          · intro habs; exact absurd (Finset.mem_univ rLast) habs
        rwa [hw_i] at hmem_i
      · simp only [hi, ↓reduceIte]
        have hi_eq : i = last := Fin.ext (by have := i.isLt; dsimp [last]; omega)
        subst hi_eq
        have hmem_l := hwDiagStar rLast
        have hrl1 : (rLast : ℕ) < n := by dsimp [rLast]; omega
        have hrl2 : ¬ ((rLast : ℕ) + 1 < n) := by dsimp [rLast]; omega
        have hdiag_l : extDiagOp A B rLast = A last := by
          dsimp only [extDiagOp]; simp only [hrl1, hrl2, ↓reduceDIte, ↓reduceIte]; rfl
        rw [hdiag_l, hqStar_last] at hmem_l
        have hw_l : wDiagStar rLast =
            -(∑ i' ∈ Finset.univ.erase last, qStar (Fin.castAdd p i') +
              ∑ j : Fin p, B j w) := by
          rw [hwDiag_eq, PiLp.neg_apply, kroneckerActCLM_apply, kroneckerActLp_apply]
          congr 1
          rw [Fin.sum_univ_add]
          congr 1
          · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
            have hl0 : extSkewMatrix n p rLast (Fin.castAdd p last) •
                qStar (Fin.castAdd p last) = 0 := by
              simp [extSkewMatrix, rLast, last]
            rw [hl0, zero_add]
            refine Finset.sum_congr rfl fun i' hi' ↦ ?_
            have hi'_ne : i' ≠ last := Finset.ne_of_mem_erase hi'
            have hci' : (i' : ℕ) ≠ n - 1 := by
              have := i'.isLt
              exact fun h ↦ hi'_ne (Fin.ext h)
            simp [extSkewMatrix, rLast, hci']
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hcj : n + (j : ℕ) ≠ n - 1 := by omega
            simp [extSkewMatrix, rLast, hcj, hB_mem j]
        rwa [hw_l] at hmem_l
    have hw_zero :
        w ∈ zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin p, B j x)) := by
      refine ⟨-(∑ j : Fin p, B j w), ⟨fun i ↦
        if (i : ℕ) + 1 < n then qStar (Fin.castAdd p i)
        else -(∑ i' ∈ Finset.univ.erase last, qStar (Fin.castAdd p i') + ∑ j : Fin p, B j w),
        fun i _ ↦ hA_mem i, ?_⟩, ∑ j : Fin p, B j w, rfl, neg_add_cancel _⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
      have hl_not : ¬ ((last : ℕ) + 1 < n) := by dsimp [last]; omega
      simp only [hl_not, ↓reduceIte]
      have herase : ∑ x ∈ Finset.univ.erase last,
          (if (x : ℕ) + 1 < n then qStar (Fin.castAdd p x)
            else -(∑ i' ∈ Finset.univ.erase last, qStar (Fin.castAdd p i') +
              ∑ j : Fin p, B j w)) =
          ∑ i' ∈ Finset.univ.erase last, qStar (Fin.castAdd p i') := by
        refine Finset.sum_congr rfl fun i' hi' ↦ ?_
        have hi'_ne : i' ≠ last := Finset.ne_of_mem_erase hi'
        have hi'_lt : (i' : ℕ) + 1 < n := by
          have := i'.isLt
          have hv : (i' : ℕ) ≠ n - 1 := fun h ↦ hi'_ne (Fin.ext h)
          omega
        simp [hi'_lt]
      rw [herase]
      abel
    let r0 : Fin (n + p) := Fin.castAdd p ⟨0, by omega⟩
    have h0_lt : ((⟨0, by omega⟩ : Fin n) : ℕ) + 1 < n := by simp; omega
    have hqStar_0 : qStar r0 =
        (d ⟨0, by omega⟩ / γBar) •
          ((d ⟨0, by omega⟩)⁻¹ • kroneckerActLp M zBar ⟨0, by omega⟩ - w) := by
      have hQ_lim := (tendsto_toWeakSpace_piLp_iff.mp (hQ_cluster φ hφ w hw0)) ⟨0, by omega⟩
      have hQ0_eq : ∀ k : ℕ, (auxQ d M N P R A B (γ (φ (ψ k))) (zSeq (φ (ψ k)))) ⟨0, by omega⟩ =
          qExt (φ (ψ k)) r0 := fun k ↦ by
        rw [auxQ_apply, auxDelta_def, auxF_def, ← hxSeq_eq (φ (ψ k))]
        dsimp only [qExt, vRaw, r0]
        simp only [h0_lt, ↓reduceIte, Fin.val_castAdd, show (0 : ℕ) < n by omega, ↓reduceDIte]
        have hf0 : ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < 0),
            P ⟨0, by omega⟩ j • B j ((xSeq (φ (ψ k))).ofLp ⟨0, by omega⟩) = 0 := by simp
        rw [show (∑ j ∈ Finset.univ.filter
              (fun j : Fin p ↦ (j : ℕ) < ((⟨0, by omega⟩ : Fin n) : ℕ)),
            P ⟨0, by omega⟩ j • B j ((xSeq (φ (ψ k))).ofLp ⟨0, by omega⟩)) = 0 from hf0, zero_sub]
        abel
      have h1 := hq_coord r0
      have h2 : Tendsto (fun k ↦ toWeakSpace ℝ X (qExt (φ (ψ k)) r0))
          atTop (𝓝 (toWeakSpace ℝ X ((auxQbar d M N γBar zBar w) ⟨0, by omega⟩))) :=
        (hQ_lim.comp hψ.tendsto_atTop).congr fun k ↦ congrArg (toWeakSpace ℝ X) (hQ0_eq k)
      have heq_lim := (toWeakSpace ℝ X).injective (tendsto_nhds_unique h1 h2)
      rw [auxQbar_apply, auxUbar_def] at heq_lim
      simp only [h0_lt, ↓reduceIte] at heq_lim
      have hIio0 : Finset.Iio (⟨0, by omega⟩ : Fin n) = ∅ := by ext j; simp
      rwa [hIio0, Finset.sum_empty, add_zero] at heq_lim
    have hmem0 : qStar r0 ∈ A ⟨0, by omega⟩ w := by
      have h := hA_mem ⟨0, by omega⟩
      simp only [h0_lt, ↓reduceIte] at h
      exact h
    rw [hqStar_0] at hmem0
    have hw_eq : w = xTarget := by
      dsimp only [xTarget]
      rw [(hA ⟨0, by omega⟩).eq_resolvent_iff_mem (div_pos hγBar_pos (hd_pos ⟨0, by omega⟩)),
        inv_div]
      exact hmem0
    exact ⟨hw_eq, hw_zero⟩
  have hx0_bd : Bornology.IsBounded (Set.range fun k ↦ xSeq k ⟨0, by omega⟩) := by
    obtain ⟨Cx, hCx⟩ := isBounded_iff_forall_norm_le.mp hx_bd
    refine isBounded_iff_forall_norm_le.mpr ⟨Cx, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (PiLp.norm_apply_le (xSeq k) ⟨0, by omega⟩).trans (hCx _ (Set.mem_range_self k))
  have hrefl_X : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) :=
    surjective_inclusionInDoubleDual_hilbert
  have hcomp_X :
      IsCompact (closure (toWeakSpace ℝ X '' Set.range (fun k ↦ xSeq k ⟨0, by omega⟩))) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl_X hx0_bd
  obtain ⟨w₀, φ₀, hφ₀, hw₀_lim⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp_X fun k ↦ Set.mem_range_self k
  obtain ⟨hw₀_eq, hw₀_zero⟩ := hcluster_id φ₀ hφ₀ w₀ hw₀_lim
  have hxTarget_zero :
      xTarget ∈ zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin p, B j x)) :=
    hw₀_eq ▸ hw₀_zero
  have hx0_weak : Tendsto (fun k ↦ toWeakSpace ℝ X (xSeq k ⟨0, by omega⟩))
      atTop (𝓝 (toWeakSpace ℝ X xTarget)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨w, τ, hτ, hlim_w⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp_X
        (u := fun k ↦ xSeq (ν (σ k)) ⟨0, by omega⟩) fun _ ↦ Set.mem_range_self _
    have hw_eq := (hcluster_id (fun k ↦ ν (σ (τ k))) (hνσ.comp hτ) w hlim_w).1
    exact ⟨fun k ↦ σ (τ k), hw_eq ▸ hlim_w⟩
  have hx_weak : Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X)) (xSeq k))
      atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
        (WithLp.toLp 2 fun _ : Fin n ↦ xTarget))) := by
    rw [tendsto_toWeakSpace_piLp_iff]
    intro i
    exact (hcluster_same ⟨0, by omega⟩ i id strictMono_id xTarget).mp hx0_weak
  exact ⟨zBar, hzBar_fix, hz_weak, hw_weak, hx_bd, hcluster_same, hp_zero, hQ_cluster,
    hxTarget_zero, hx_weak⟩

/-- **Theorem `\label{t:dist-FB-convergence}` (Convergence of relocated distributed forward-backward
methods)**: under Assumption `\label{a:stand}`, maximal monotonicity of $A_1, \dots, A_n$,
$\beta$-cocoercivity of $B_1, \dots, B_p$ ($\beta > 0$), nonempty solution set
$\mathrm{zer}(\sum_i A_i + \sum_j B_j) \neq \varnothing$, $\gamma_k \to \bar{\gamma}$ in
$\Gamma \subseteq (0, 2/\mu)$ with $\sum_k (\gamma_{k+1} - \gamma_k)_+ < \infty$, $(\theta_k)$
bounded and separated from zero, $(\lambda_k)$ separated from zero, and
$\liminf_k (2 - \gamma_k \mu - 2 \lambda_k \theta_k) > 0$, the sequences $(\mathbf{z}_k)$ and
$(\mathbf{w}_k)$ generated by `\eqref{e:var-FB}` with `fbRelocator` converge weakly to a point
$\bar{\mathbf{z}} \in \mathrm{Fix}(T_{\bar\theta, \bar\gamma})$ (for every $\bar{\theta} > 0$,
including $\liminf_k \theta_k$), and $(\mathbf{x}_k)$ converges weakly to
$(\bar{x}, \dots, \bar{x})$ with
$\bar{x} = J_{(\bar\gamma / d_0) A_0}(d_0^{-1} (\mathbf{M}\bar{\mathbf{z}})_0) \in
\mathrm{zer}(\sum_i A_i + \sum_j B_j)$. -/
theorem distFBIter_convergence [CompleteSpace X]
    (hn : 2 ≤ n)
    {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    (hStand : IsDistFBStand d M N P R)
    {A : Fin n → X → Set X} {B : Fin p → X → X} {β : ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hzer : (zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin p, B j x))).Nonempty)
    {Γ : Set ℝ} (hΓ_pos : ∀ γ ∈ Γ, 0 < γ)
    (hΓ_upper : ∀ γ ∈ Γ, γ * fbCocoConstant P R M β < 2)
    {θ γ lam : ℕ → ℝ} {γBar : ℝ} (z₀ : PiLp 2 (fun _ : Fin m ↦ X))
    {θMin θMax lamMin : ℝ} (hθMin : 0 < θMin)
    (hθ_bounds : ∀ k, θMin ≤ θ k ∧ θ k ≤ θMax)
    (hlamMin : 0 < lamMin) (hlam_ge : ∀ k, lamMin ≤ lam k)
    (hγ_mem : ∀ k, γ k ∈ Γ) (hγBar_mem : γBar ∈ Γ)
    (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hγ_posPart : Summable (fun k ↦ max (γ (k + 1) - γ k) 0))
    (hliminf : (0 : EReal) < Filter.liminf
      (fun k ↦ ((2 - γ k * fbCocoConstant P R M β - 2 * lam k * θ k : ℝ) : EReal)) atTop) :
    ∃ zBar : PiLp 2 (fun _ : Fin m ↦ X),
      (∀ θBar > 0, zBar ∈ Function.fixedPoints (fbOp d M N P R A B θBar γBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin m ↦ X))
          (distFBIterZ d M N P R A B (fbRelocator d M N P R A B) θ γ lam z₀ k))
        atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin m ↦ X)) zBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin m ↦ X))
          (distFBIterW d M N P R A B (fbRelocator d M N P R A B) θ γ lam z₀ k))
        atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin m ↦ X)) zBar)) ∧
      (let xBar := resolvent (A ⟨0, by omega⟩) (γBar / d ⟨0, by omega⟩)
          ((d ⟨0, by omega⟩)⁻¹ • kroneckerActLp M zBar ⟨0, by omega⟩);
        xBar ∈ zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin p, B j x)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
            (distFBIterX d M N P R A B (fbRelocator d M N P R A B) θ γ lam z₀ k))
          atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
            (WithLp.toLp 2 fun _ : Fin n ↦ xBar)))) := by
  have hQ := fbRelocator_isFixedPointRelocator_of_stand hn hStand hA hβ hB hθMin hΓ_pos
  have hL_sum := summable_fbRelocatorLipConst_sub_one (hStand.pos_diag hn) M N P R hβ.le
    (fun k ↦ hΓ_pos (γ k) (hγ_mem k)) (hΓ_pos γBar hγBar_mem) hγ_lim hγ_posPart
  obtain ⟨zBar, hzBar_fix, hz_weak, hw_weak, _, _, _, _, hx_res⟩ :=
    distFBIter_resolvent_asymptotics hn hStand hA hβ hB hzer hΓ_pos hΓ_upper z₀
      hθMin hθ_bounds hlamMin hlam_ge hγ_mem hγBar_mem hγ_lim hQ hL_sum hliminf
  exact ⟨zBar, hzBar_fix, hz_weak, hw_weak, hx_res⟩

/-- Strong convergence specialization of `distFBIter_convergence` when $X$ is
finite-dimensional. -/
theorem distFBIter_convergence_of_finiteDimensional [FiniteDimensional ℝ X]
    (hn : 2 ≤ n)
    {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    (hStand : IsDistFBStand d M N P R)
    {A : Fin n → X → Set X} {B : Fin p → X → X} {β : ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hzer : (zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin p, B j x))).Nonempty)
    {Γ : Set ℝ} (hΓ_pos : ∀ γ ∈ Γ, 0 < γ)
    (hΓ_upper : ∀ γ ∈ Γ, γ * fbCocoConstant P R M β < 2)
    {θ γ lam : ℕ → ℝ} {γBar : ℝ} (z₀ : PiLp 2 (fun _ : Fin m ↦ X))
    {θMin θMax lamMin : ℝ} (hθMin : 0 < θMin)
    (hθ_bounds : ∀ k, θMin ≤ θ k ∧ θ k ≤ θMax)
    (hlamMin : 0 < lamMin) (hlam_ge : ∀ k, lamMin ≤ lam k)
    (hγ_mem : ∀ k, γ k ∈ Γ) (hγBar_mem : γBar ∈ Γ)
    (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hγ_posPart : Summable (fun k ↦ max (γ (k + 1) - γ k) 0))
    (hliminf : (0 : EReal) < Filter.liminf
      (fun k ↦ ((2 - γ k * fbCocoConstant P R M β - 2 * lam k * θ k : ℝ) : EReal)) atTop) :
    ∃ zBar : PiLp 2 (fun _ : Fin m ↦ X),
      (∀ θBar > 0, zBar ∈ Function.fixedPoints (fbOp d M N P R A B θBar γBar)) ∧
      Tendsto (distFBIterZ d M N P R A B (fbRelocator d M N P R A B) θ γ lam z₀)
        atTop (𝓝 zBar) ∧
      Tendsto (distFBIterW d M N P R A B (fbRelocator d M N P R A B) θ γ lam z₀)
        atTop (𝓝 zBar) ∧
      (let xBar := resolvent (A ⟨0, by omega⟩) (γBar / d ⟨0, by omega⟩)
          ((d ⟨0, by omega⟩)⁻¹ • kroneckerActLp M zBar ⟨0, by omega⟩);
        xBar ∈ zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin p, B j x)) ∧
        Tendsto (distFBIterX d M N P R A B (fbRelocator d M N P R A B) θ γ lam z₀)
          atTop (𝓝 (WithLp.toLp 2 fun _ : Fin n ↦ xBar))) := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  obtain ⟨zBar, hzBar_fix, hz_weak, hw_weak, hxBar_mem, hx_weak⟩ :=
    distFBIter_convergence hn hStand hA hβ hB hzer hΓ_pos hΓ_upper z₀
      hθMin hθ_bounds hlamMin hlam_ge hγ_mem hγBar_mem hγ_lim hγ_posPart hliminf
  exact ⟨zBar, hzBar_fix,
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hz_weak,
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hw_weak,
    hxBar_mem,
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_weak⟩

/-- Residual complexity specialization for distributed forward-backward methods: under the
assumptions of Theorem `\label{t:dist-FB-convergence}`, the squared residuals
$\|\mathbf{z}_k - T_{\theta_k, \gamma_k}(\mathbf{z}_k)\|^2$ are summable,
$\min_{i \le k} \|\mathbf{z}_i - T_{\theta_i, \gamma_i}(\mathbf{z}_i)\|^2 = o(1/(k+1))$, and the
ergodic residual satisfies $O(1/\sqrt{k+1})$. -/
theorem distFBIter_residual_complexity [CompleteSpace X]
    (hn : 2 ≤ n)
    {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    (hStand : IsDistFBStand d M N P R)
    {A : Fin n → X → Set X} {B : Fin p → X → X} {β : ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hzer : (zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin p, B j x))).Nonempty)
    {Γ : Set ℝ} (hΓ_pos : ∀ γ ∈ Γ, 0 < γ)
    (hΓ_upper : ∀ γ ∈ Γ, γ * fbCocoConstant P R M β < 2)
    {θ γ lam : ℕ → ℝ} {γBar : ℝ} (z₀ : PiLp 2 (fun _ : Fin m ↦ X))
    {θMin θMax lamMin : ℝ} (hθMin : 0 < θMin)
    (hθ_bounds : ∀ k, θMin ≤ θ k ∧ θ k ≤ θMax)
    (hlamMin : 0 < lamMin) (hlam_ge : ∀ k, lamMin ≤ lam k)
    (hγ_mem : ∀ k, γ k ∈ Γ) (hγBar_mem : γBar ∈ Γ)
    (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hγ_posPart : Summable (fun k ↦ max (γ (k + 1) - γ k) 0))
    (hliminf : (0 : EReal) < Filter.liminf
      (fun k ↦ ((2 - γ k * fbCocoConstant P R M β - 2 * lam k * θ k : ℝ) : EReal)) atTop) :
    let r : ℕ → PiLp 2 (fun _ : Fin m ↦ X) := fun k ↦
      distFBIterZ d M N P R A B (fbRelocator d M N P R A B) θ γ lam z₀ k -
        fbOp d M N P R A B (θ k) (γ k)
          (distFBIterZ d M N P R A B (fbRelocator d M N P R A B) θ γ lam z₀ k);
    Summable (fun k ↦ ‖r k‖ ^ 2) ∧
      Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) *
        (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
          (fun i ↦ ‖r i‖ ^ 2)) atTop (𝓝 0) ∧
      Asymptotics.IsBigO atTop
        (fun k : ℕ ↦ ‖((k : ℝ) + 1)⁻¹ • ∑ i ∈ Finset.range (k + 1), r i‖)
        (fun k : ℕ ↦ 1 / Real.sqrt ((k : ℝ) + 1)) := by
  have : NeZero n := ⟨by omega⟩
  set μ : ℝ := fbCocoConstant P R M β
  let Θ : Set ℝ := Set.Icc θMin θMax
  let η : ℝ → ℝ → ℝ := fun θ' γ' ↦ 2 * θ' / (2 - γ' * μ)
  have hθMax_pos : 0 < θMax := hθMin.trans_le (hθ_bounds 0).1 |>.trans_le (hθ_bounds 0).2
  have hT_ca : ∀ θ' ∈ Θ, ∀ γ' ∈ Γ, IsConicallyAveraged (η θ' γ') (fbOp d M N P R A B θ' γ') :=
    fun θ' hθ' γ' hγ' ↦
      fbOp_isConicallyAveraged_of_stand hn hStand hA hβ hB (hθMin.trans_le hθ'.1)
        (hΓ_pos γ' hγ') (hΓ_upper γ' hγ')
  have hfix_eq : ∀ θ' ∈ Θ, ∀ γ' ∈ Γ,
      Function.fixedPoints (fbOp d M N P R A B θ' γ') =
        Function.fixedPoints (fbOp d M N P R A B θMin γ') := fun θ' hθ' γ' _ ↦ by
    ext z
    rw [mem_fixedPoints_fbOp_iff_const hStand.ker_transpose d N P R A B (hθMin.trans_le hθ'.1),
      mem_fixedPoints_fbOp_iff_const hStand.ker_transpose d N P R A B hθMin]
  have hfix_ne : ∀ γ' ∈ Γ, (Function.fixedPoints (fbOp d M N P R A B θMin γ')).Nonempty :=
    fun γ' hγ' ↦ (nonempty_fixedPoints_fbOp_iff_nonempty_zeroSet_of_stand hn hStand hA
      hθMin (hΓ_pos γ' hγ')).mpr hzer
  have hQ := fbRelocator_isFixedPointRelocator_of_stand hn hStand hA hβ hB hθMin hΓ_pos
  have hLsq_sum := summable_fbRelocatorLipConst_sq_sub_one (hStand.pos_diag hn) M N P R hβ.le
    (fun k ↦ hΓ_pos (γ k) (hγ_mem k)) (hΓ_pos γBar hγBar_mem) hγ_lim hγ_posPart
  obtain ⟨δ₀, hδ₀_pos, k₀, hk₀⟩ := eventually_ge_of_pos_lt_liminf_conv hliminf
  have hlam_pos : ∀ k, 0 < lam k := fun k ↦ hlamMin.trans_le (hlam_ge k)
  have hliminf_rate : (0 : EReal) < Filter.liminf
      (fun k ↦ (((η (θ k) (γ k))⁻¹ * lam k *
        (1 - η (θ k) (γ k) * lam k) : ℝ) : EReal)) atTop := by
    let cRate : ℝ := lamMin * δ₀ / (2 * θMax)
    have hcRate_pos : 0 < cRate := by dsimp only [cRate]; positivity
    have hev : ∀ᶠ k in atTop,
        ((cRate : ℝ) : EReal) ≤
          (((η (θ k) (γ k))⁻¹ * lam k * (1 - η (θ k) (γ k) * lam k) : ℝ) : EReal) := by
      refine eventually_atTop.mpr ⟨k₀, fun k hk ↦ EReal.coe_le_coe_iff.mpr ?_⟩
      have hden_pos : 0 < 2 - γ k * μ := sub_pos.mpr (hΓ_upper (γ k) (hγ_mem k))
      have hθk_pos : 0 < θ k := hθMin.trans_le (hθ_bounds k).1
      have hrew : (η (θ k) (γ k))⁻¹ * lam k * (1 - η (θ k) (γ k) * lam k) =
          (lam k * (2 - γ k * μ - 2 * lam k * θ k)) / (2 * θ k) := by
        dsimp only [η]; field_simp [hθk_pos.ne', hden_pos.ne']
      rw [hrew]
      have hnum : lamMin * δ₀ ≤ lam k * (2 - γ k * μ - 2 * lam k * θ k) :=
        mul_le_mul (hlam_ge k) (hk₀ k hk) hδ₀_pos.le (hlam_pos k).le
      calc cRate = (lamMin * δ₀) / (2 * θMax) := rfl
        _ ≤ (lam k * (2 - γ k * μ - 2 * lam k * θ k)) / (2 * θMax) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (lam k * (2 - γ k * μ - 2 * lam k * θ k)) / (2 * θ k) := by
            have hnum_nn : 0 ≤ lam k * (2 - γ k * μ - 2 * lam k * θ k) :=
              (mul_nonneg hlamMin.le hδ₀_pos.le).trans hnum
            exact div_le_div_of_nonneg_left hnum_nn (by positivity)
              (by linarith [(hθ_bounds k).2])
    exact lt_of_lt_of_le (EReal.coe_pos.mpr hcRate_pos) (Filter.le_liminf_of_le ⟨⊤, by simp⟩ hev)
  have hcomp := relocIter_residual_complexity hT_ca hfix_eq hfix_ne hQ z₀ hθ_bounds hγ_mem
    hγBar_mem hγ_lim hLsq_sum hlam_pos hliminf_rate
  simpa only [← distFBIterZ_eq_relocIter] using hcomp

end MainConvergence

end Papers.arxiv_2601_15531
