module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. E. Chorfi, A. Habbal, M. Jahid, L.
   Maniar, A. Ratnani, "Backward problem for a degenerate viscous Hamilton-Jacobi equation:
   stability and numerical identification", arXiv:2603.09509v1, https://arxiv.org/abs/2603.09509v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09509.SemigroupWellPosedness
public import PaperLib.Analysis.Convex.AdjointRangeRepresenter
import Mathlib.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Inverse Identification, Logarithmic Convexity, and Variational Well-Posedness

Formalizes the input-output operator $\Psi$, its injectivity and non-surjectivity (`lemma1`),
the logarithmic convexity stability estimate (`convx`), the Fr\'echet differentiability of the
misfit and Tikhonov functionals (`\eqref{34}`), the 1-Lipschitz continuity and monotonicity of the
gradient (`lemmaexi`), and the existence and uniqueness of quasi-solutions on the admissible ball
$W$ (`arXiv:2603.09509`, Section 4).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_09509

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace

/-! ### Input-output operator $\Psi$ (`Identication_HJ.tex:615-628`) -/

section InputOutputOperator

/-- The input-output operator $\Psi(f) = S(T) f$ mapping initial data $f \in L^2_{1/a}(0,1)$ to
the terminal state $u(\cdot, T; f) \in L^2_{1/a}(0,1)$. -/
def inputOutputOp {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (T : ℝ) :
    L2InvWeight a →L[ℝ] L2InvWeight a :=
  (degenerateSemigroup ha).toStronglyContinuousSemigroup.realOperator T

/-- Definitional characterization of `inputOutputOp`. -/
theorem inputOutputOp_def {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (T : ℝ) :
    inputOutputOp ha T =
      (degenerateSemigroup ha).toStronglyContinuousSemigroup.realOperator T := by
  unfold inputOutputOp; rfl

/-- Evaluation of `inputOutputOp` in terms of the semigroup real operator. -/
@[simp]
theorem inputOutputOp_apply {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (T : ℝ)
    (f : L2InvWeight a) :
    inputOutputOp ha T f =
      (degenerateSemigroup ha).toStronglyContinuousSemigroup.realOperator T f := by
  unfold inputOutputOp; rfl

/-- Terminal value of the weak solution of `\eqref{eq1to10}` equals `inputOutputOp ha T f`. -/
theorem weakLinearSol_terminal_eq_inputOutputOp {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 < T) {u : WeakSpaceTimeH1 a T} {f : L2InvWeight a}
    (hu : IsWeakLinearSol a hT u f) :
    u.uCont ⟨T, right_mem_Icc.mpr hT.le⟩ = inputOutputOp ha T f :=
  (weakLinearSol_eq_semigroup ha hT hu ⟨T, right_mem_Icc.mpr hT.le⟩).trans
    (inputOutputOp_apply ha T f).symm

/-- For every `T ≥ 0`, `inputOutputOp ha T` is self-adjoint on $L^2_{1/a}(0,1)$. -/
theorem inputOutputOp_isSelfAdjoint {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 ≤ T) :
    IsSelfAdjoint (inputOutputOp ha T) := by
  rw [inputOutputOp_def]; exact degenerateSemigroup_isSelfAdjoint ha hT

/-- `inputOutputOp ha T` is a contraction for every `T : ℝ`. -/
theorem norm_inputOutputOp_le_one {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (T : ℝ) :
    ‖inputOutputOp ha T‖ ≤ 1 := by
  rw [inputOutputOp_def]; exact (degenerateSemigroup ha).contracting_real T

/-- For every `T ≥ 0`, `inputOutputOp ha T` is positive semidefinite. -/
theorem inner_self_inputOutputOp_nonneg {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 ≤ T) (f : L2InvWeight a) :
    0 ≤ ⟪f, inputOutputOp ha T f⟫_ℝ := by
  let S := (degenerateSemigroup ha).toStronglyContinuousSemigroup
  have hT2 : 0 ≤ T / 2 := div_nonneg hT two_pos.le
  have hsa : ∀ x y : L2InvWeight a,
      ⟪S.realOperator (T / 2) x, y⟫_ℝ = ⟪x, S.realOperator (T / 2) y⟫_ℝ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (degenerateSemigroup_isSelfAdjoint ha hT2)
  have hsplit : inputOutputOp ha T f = S.realOperator (T / 2) (S.realOperator (T / 2) f) := by
    rw [inputOutputOp_apply, ← S.realOperator_add_apply (T / 2) (T / 2) hT2 hT2, add_halves]
  rw [hsplit, ← hsa f (S.realOperator (T / 2) f), real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- Backward uniqueness: for `T > 0`, `inputOutputOp ha T` is injective. -/
theorem inputOutputOp_injective {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 < T) :
    Function.Injective (inputOutputOp ha T) := by
  let S := (degenerateSemigroup ha).toStronglyContinuousSemigroup
  have hker_zero : ∀ f : L2InvWeight a, inputOutputOp ha T f = 0 → f = 0 := by
    intro f hf
    have hker : ∀ n : ℕ, S.realOperator (T / 2 ^ n) f = 0 := by
      intro n; induction n with
      | zero => simpa [inputOutputOp_apply] using hf
      | succ n ih =>
        set t : ℝ := T / 2 ^ (n + 1)
        have ht : 0 ≤ t := by positivity
        have htt : t + t = T / 2 ^ n := by dsimp only [t]; rw [pow_succ]; ring
        have hsa : ∀ x y : L2InvWeight a,
            ⟪S.realOperator t x, y⟫_ℝ = ⟪x, S.realOperator t y⟫_ℝ :=
          ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
            (degenerateSemigroup_isSelfAdjoint ha ht)
        have hsq : ‖S.realOperator t f‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq, hsa, ← S.realOperator_add_apply t t ht ht, htt, ih,
            inner_zero_right]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have ht_lim : Tendsto (fun n : ℕ ↦ T / (2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have hc := (S.realOperator_continuousAt_zero f).tendsto
    rw [S.realOperator_zero_apply] at hc
    have h0_lim : Tendsto (fun n : ℕ ↦ S.realOperator (T / (2 : ℝ) ^ n) f) atTop (𝓝 0) := by
      simp_rw [hker]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (hc.comp ht_lim) h0_lim
  intro f₁ f₂ h
  exact sub_eq_zero.mp (hker_zero (f₁ - f₂) (by rw [map_sub, h, sub_self]))

/-- Non-surjectivity of the input-output operator (`lemma1`, `Identication_HJ.tex:621-628`). -/
theorem inputOutputOp_not_surjective {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 < T) :
    ¬ Function.Surjective (inputOutputOp ha T) := by
  intro hsurj
  let g₀ : ℝ → ℝ := Set.indicator (Set.Icc (1 / 4 : ℝ) (3 / 4)) (fun _ ↦ (1 : ℝ))
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hg₀_mem_vol : MemLp g₀ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    MemLp.of_bound (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)
        · dsimp only [g₀]; rw [Set.indicator_of_mem hx]; norm_num
        · dsimp only [g₀]; rw [Set.indicator_of_notMem hx]; norm_num)
  have htsupp_sub : tsupport g₀ ⊆ Set.Icc (1 / 4 : ℝ) (3 / 4) :=
    closure_minimal (fun x hx ↦ by by_contra hn; exact hx (Set.indicator_of_notMem hn _))
      isClosed_Icc
  have hg₀_mem : MemLp g₀ 2 (invWeightMeasure a) :=
    ha.memLp_two_invWeight_of_tsupport_subset hg₀_mem_vol
      (isCompact_Icc.of_isClosed_subset isClosed_closure htsupp_sub)
      (htsupp_sub.trans (Set.Icc_subset_Ioo (by norm_num) (by norm_num)))
  obtain ⟨f, hf⟩ := hsurj (hg₀_mem.toLp g₀)
  let v : H1InvWeight a := degenerateSemigroupH1 ha hT f
  have hae : (fun x ↦ v.continuousRep (projIcc 0 1 zero_le_one x)) =ᵐ[volume.restrict
      (Set.Ioo (0 : ℝ) 1)] g₀ := by
    have h2 : (v.toL2Inv : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g₀ := by
      rw [degenerateSemigroupH1_toL2Inv, ← inputOutputOp_apply ha T f, hf]
      exact ha.ae_invWeightMeasure_iff.mp hg₀_mem.coeFn_toLp
    exact (v.value_ae_eq_continuousRep ha).symm.trans h2
  obtain ⟨δ', hδ', hball⟩ := Metric.continuousAt_iff.mp
    (v.continuousRep.continuous.continuousAt (x := ⟨1 / 4, ⟨by norm_num, by norm_num⟩⟩))
    (1 / 2) (by norm_num)
  set δ : ℝ := min δ' (1 / 4)
  have hδ : 0 < δ := lt_min hδ' (by norm_num)
  have hex : ∀ c d : ℝ, 0 ≤ c → c < d → d ≤ 1 →
      ∃ x ∈ Set.Ioo c d, v.continuousRep (projIcc 0 1 zero_le_one x) = g₀ x := by
    intro c d hc0 hcd hd1
    have hsub : Set.Ioo c d ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx ↦ ⟨hc0.trans_lt hx.1, hx.2.trans_le hd1⟩
    have hpos : 0 < (volume.restrict (Set.Ioo (0 : ℝ) 1)) (Set.Ioo c d) := by
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
      simp [hcd]
    have : (ae ((volume.restrict (Set.Ioo (0 : ℝ) 1)).restrict (Set.Ioo c d))).NeBot :=
      MeasureTheory.ae_neBot.mpr (by simpa [Measure.restrict_apply_univ] using hpos.ne')
    obtain ⟨x, hx_eq, hx_mem⟩ :=
      ((ae_restrict_of_ae (s := Set.Ioo c d) hae).and
        (ae_restrict_mem (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) measurableSet_Ioo)).exists
    exact ⟨x, hx_mem, hx_eq⟩
  have hminR : δ ≤ 1 / 4 := min_le_right _ _
  have hminL : δ ≤ δ' := min_le_left _ _
  obtain ⟨x₁, hx₁, hfx₁⟩ := hex (1 / 4 - δ) (1 / 4) (by linarith) (by linarith) (by norm_num)
  obtain ⟨x₂, hx₂, hfx₂⟩ := hex (1 / 4) (1 / 4 + δ) (by norm_num) (by linarith) (by linarith)
  have hx₁_icc : x₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
  have hx₂_icc : x₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
  have hg₀_x₁ : g₀ x₁ = 0 := Set.indicator_of_notMem
    (fun hm : x₁ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ↦ by linarith [hx₁.2, hm.1]) _
  have hg₀_x₂ : g₀ x₂ = 1 :=
    Set.indicator_of_mem (⟨hx₂.1.le, by linarith [hx₂.2]⟩ : x₂ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) _
  have hdist : ∀ x (hx : x ∈ Set.Icc (0 : ℝ) 1), |x - 1 / 4| < δ' →
      |v.continuousRep ⟨x, hx⟩ - v.continuousRep ⟨1 / 4, ⟨by norm_num, by norm_num⟩⟩| < 1 / 2 :=
    fun x hx hd ↦ by
      simpa [Real.dist_eq, Subtype.dist_eq] using
        hball (by simpa [Subtype.dist_eq, Real.dist_eq] using hd)
  have hv₁ := hdist x₁ hx₁_icc (abs_lt.mpr ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩)
  have hv₂ := hdist x₂ hx₂_icc (abs_lt.mpr ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩)
  rw [← projIcc_of_mem zero_le_one hx₁_icc, hfx₁, hg₀_x₁, zero_sub, abs_neg] at hv₁
  rw [← projIcc_of_mem zero_le_one hx₂_icc, hfx₂, hg₀_x₂] at hv₂
  linarith [abs_lt.mp hv₁, abs_lt.mp hv₂]

end InputOutputOperator

/-! ### Logarithmic convexity estimate (`convx`, `Identication_HJ.tex:642-671`) -/

section LogarithmicConvexity

/-- Logarithmic convexity estimate (`convx`, `Identication_HJ.tex:642-671`) for all initial data
$f \in L^2_{1/a}(0,1)$ and $t \in [0, T]$. -/
theorem semigroup_log_convexity {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 < T) (f : L2InvWeight a) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖(degenerateSemigroup ha).toStronglyContinuousSemigroup.realOperator t f‖ ≤
      ‖f‖ ^ (1 - t / T) * ‖inputOutputOp ha T f‖ ^ (t / T) := by
  let S := (degenerateSemigroup ha).toStronglyContinuousSemigroup
  by_cases hf0 : f = 0
  · subst hf0; simp only [map_zero, norm_zero]; positivity
  have hpos : ∀ s : ℝ, 0 ≤ s → 0 < ‖S.realOperator s f‖ := by
    intro s hs; rcases hs.eq_or_lt with rfl | hs_pos
    · rw [S.realOperator_zero_apply]; exact norm_pos_iff.mpr hf0
    · exact norm_pos_iff.mpr fun hs0 ↦ hf0
        (inputOutputOp_injective ha hs_pos (by rw [inputOutputOp_apply, hs0, map_zero]))
  let φ : ℝ → ℝ := fun s ↦ Real.log (‖S.realOperator s f‖ ^ 2)
  have hmid : ∀ s h : ℝ, 0 ≤ s → 0 ≤ h → φ (s + h) ≤ (φ s + φ (s + 2 * h)) / 2 := by
    intro s h hs hh
    have hsa : ∀ x y : L2InvWeight a,
        ⟪S.realOperator h x, y⟫_ℝ = ⟪x, S.realOperator h y⟫_ℝ :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (degenerateSemigroup_isSelfAdjoint ha hh)
    have hinner : ‖S.realOperator (s + h) f‖ ^ 2 =
        ⟪S.realOperator s f, S.realOperator (s + 2 * h) f⟫_ℝ := by
      have h1 : S.realOperator (s + h) f = S.realOperator h (S.realOperator s f) := by
        rw [add_comm, S.realOperator_add_apply h s hh hs]
      have h2 : S.realOperator h (S.realOperator h (S.realOperator s f)) =
          S.realOperator (s + 2 * h) f := by
        rw [← S.realOperator_add_apply h h hh hh,
          ← S.realOperator_add_apply (h + h) s (add_nonneg hh hh) hs]; congr 1; ring
      rw [← real_inner_self_eq_norm_sq, h1, hsa, h2]
    have hcs : ‖S.realOperator (s + h) f‖ ^ 2 ≤
        ‖S.realOperator s f‖ * ‖S.realOperator (s + 2 * h) f‖ :=
      hinner ▸ (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hsq : (‖S.realOperator (s + h) f‖ ^ 2) ^ 2 ≤
        ‖S.realOperator s f‖ ^ 2 * ‖S.realOperator (s + 2 * h) f‖ ^ 2 :=
      (pow_le_pow_left₀ (sq_nonneg _) hcs 2).trans_eq (mul_pow _ _ _)
    have hlog := Real.log_le_log (sq_pos_of_pos (sq_pos_of_pos (hpos (s + h) (add_nonneg hs hh))))
      hsq
    rw [Real.log_pow, Real.log_mul (sq_pos_of_pos (hpos s hs)).ne'
      (sq_pos_of_pos (hpos (s + 2 * h) (by linarith))).ne'] at hlog
    dsimp only [φ]; push_cast at hlog; linarith
  have hdyadic : ∀ n k : ℕ, k ≤ 2 ^ n →
      φ ((k : ℝ) / (2 : ℝ) ^ n * T) ≤
        (1 - (k : ℝ) / (2 : ℝ) ^ n) * φ 0 + ((k : ℝ) / (2 : ℝ) ^ n) * φ T := by
    intro n; induction n with
    | zero =>
      intro k hk; have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl <;> simp
    | succ n ih =>
      intro k hk
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hm_le : m ≤ 2 ^ n := by rw [pow_succ'] at hk; omega
        have hfrac : (k : ℝ) / (2 : ℝ) ^ (n + 1) = (m : ℝ) / (2 : ℝ) ^ n := by
          rw [hm, pow_succ]; push_cast; ring
        rw [hfrac]; exact ih m hm_le
      · have hm_le : m ≤ 2 ^ n := by rw [hm, pow_succ'] at hk; omega
        have hm1_le : m + 1 ≤ 2 ^ n := by rw [hm, pow_succ'] at hk; omega
        have hsh : (m : ℝ) / (2 : ℝ) ^ n * T + T / (2 : ℝ) ^ (n + 1) =
            (k : ℝ) / (2 : ℝ) ^ (n + 1) * T := by rw [hm, pow_succ]; push_cast; ring
        have hs2h : (m : ℝ) / (2 : ℝ) ^ n * T + 2 * (T / (2 : ℝ) ^ (n + 1)) =
            ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n * T := by rw [pow_succ]; push_cast; ring
        have hmid_ineq := hmid ((m : ℝ) / (2 : ℝ) ^ n * T) (T / (2 : ℝ) ^ (n + 1))
          (by positivity) (by positivity)
        rw [hsh, hs2h] at hmid_ineq
        have hsum := div_le_div_of_nonneg_right
          (add_le_add (ih m hm_le) (ih (m + 1) hm1_le)) (by norm_num : (0 : ℝ) ≤ 2)
        have hcoeff : (k : ℝ) / (2 : ℝ) ^ (n + 1) =
            ((m : ℝ) / (2 : ℝ) ^ n + ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) / 2 := by
          rw [hm, pow_succ]; push_cast; ring
        refine (hmid_ineq.trans hsum).trans_eq ?_; rw [hcoeff]; ring
  have hcont_φ : ContinuousOn φ (Set.Icc (0 : ℝ) T) :=
    (((S.realOperator_continuousOn_Ici f).mono Set.Icc_subset_Ici_self).norm.pow 2).log
      fun s hs ↦ (sq_pos_of_pos (hpos s hs.1)).ne'
  let k : ℕ → ℕ := fun n ↦ ⌊(t / T) * (2 : ℝ) ^ n⌋₊
  have hk_le : ∀ n : ℕ, k n ≤ 2 ^ n := fun n ↦ Nat.floor_le_of_le <| by
    simpa using mul_le_mul_of_nonneg_right ((div_le_one hT).mpr ht.2)
      (by positivity : (0 : ℝ) ≤ 2 ^ n)
  let tseq : ℕ → ℝ := fun n ↦ (k n : ℝ) / (2 : ℝ) ^ n * T
  have htseq_mem : ∀ n : ℕ, tseq n ∈ Set.Icc (0 : ℝ) T := fun n ↦ ⟨by positivity,
    mul_le_of_le_one_left hT.le ((div_le_one (by positivity)).mpr (by exact_mod_cast hk_le n))⟩
  have htseq_lim : Tendsto tseq atTop (𝓝 t) := by
    have h1 : ∀ n : ℕ, (t / T) * (2 : ℝ) ^ n * (T / (2 : ℝ) ^ n) = t := fun n ↦ by
      field_simp [hT.ne']
    have hlow : ∀ n : ℕ, t - T / (2 : ℝ) ^ n ≤ tseq n := fun n ↦ by
      have hm := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one ((t / T) * (2 : ℝ) ^ n)).le
        (by positivity : (0 : ℝ) ≤ T / (2 : ℝ) ^ n)
      have h2 : ((k n : ℝ) + 1) * (T / (2 : ℝ) ^ n) = tseq n + T / (2 : ℝ) ^ n := by
        dsimp [tseq]; ring
      linarith [h1 n]
    have hhigh : ∀ n : ℕ, tseq n ≤ t := fun n ↦ by
      have hf := Nat.floor_le (mul_nonneg (div_nonneg ht.1 hT.le) (by positivity : (0 : ℝ) ≤ 2 ^ n))
      have hm := mul_le_mul_of_nonneg_right hf (by positivity : (0 : ℝ) ≤ T / (2 : ℝ) ^ n)
      have h2 : (k n : ℝ) * (T / (2 : ℝ) ^ n) = tseq n := by dsimp [tseq]; ring
      linarith [h1 n]
    have hlow_lim : Tendsto (fun n : ℕ ↦ t - T / (2 : ℝ) ^ n) atTop (𝓝 t) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub
        ((tendsto_const_nhds (x := T)).div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds hlow hhigh
  have hfrac_lim : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 (t / T)) := by
    simpa [tseq, mul_div_cancel_right₀ _ hT.ne'] using htseq_lim.div_const T
  have hrhs_lim := (((tendsto_const_nhds (x := (1 : ℝ))).sub hfrac_lim).mul_const (φ 0)).add
    (hfrac_lim.mul_const (φ T))
  have hlhs_lim : Tendsto (fun n : ℕ ↦ φ (tseq n)) atTop (𝓝 (φ t)) :=
    (hcont_φ t ht).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨htseq_lim, Eventually.of_forall htseq_mem⟩)
  have hexp := Real.exp_le_exp.mpr
    (le_of_tendsto_of_tendsto' hlhs_lim hrhs_lim fun n ↦ hdyadic n (k n) (hk_le n))
  have hpow_exp : ∀ c x : ℝ, 0 < x → Real.exp (c * Real.log (x ^ 2)) = (x ^ c) ^ 2 := by
    intro c x hx
    rw [mul_comm c _, ← Real.rpow_def_of_pos (sq_pos_of_pos hx), ← Real.rpow_natCast x 2,
      ← Real.rpow_mul hx.le, ← Real.rpow_natCast (x ^ c) 2, ← Real.rpow_mul hx.le, mul_comm]
  have hL : Real.exp (φ t) = ‖S.realOperator t f‖ ^ 2 := Real.exp_log (sq_pos_of_pos (hpos t ht.1))
  have hR : Real.exp ((1 - t / T) * φ 0 + (t / T) * φ T) =
      (‖f‖ ^ (1 - t / T) * ‖inputOutputOp ha T f‖ ^ (t / T)) ^ 2 := by
    have hTpos : 0 < ‖inputOutputOp ha T f‖ := by rw [inputOutputOp_apply]; exact hpos T hT.le
    rw [Real.exp_add, mul_pow]
    dsimp only [φ]
    rw [S.realOperator_zero_apply, ← inputOutputOp_apply ha T f,
      hpow_exp _ _ (norm_pos_iff.mpr hf0), hpow_exp _ _ hTpos]
  rw [hL, hR] at hexp
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hexp

/-- Logarithmic convexity estimate (`convx`) for initial data in the admissible ball `‖f‖ ≤ M`. -/
theorem semigroup_log_convexity_admissible {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 < T) {M : ℝ} (f : L2InvWeight a) (hf : ‖f‖ ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖(degenerateSemigroup ha).toStronglyContinuousSemigroup.realOperator t f‖ ≤
      M ^ (1 - t / T) * ‖inputOutputOp ha T f‖ ^ (t / T) := by
  have h1 : 1 - t / T ≥ 0 := sub_nonneg.mpr ((div_le_one hT).mpr ht.2)
  exact (semigroup_log_convexity ha hT f ht).trans (by gcongr)

end LogarithmicConvexity

/-! ### Admissible set, cost functionals, Fr\'echet derivative, monotonicity, and minimizers -/

section CostFunctionalAndMinimizers

/-- The admissible set $W = \{f \in L^2_{1/a}(0,1) : \|f\|_{1/a} \le M\}$. -/
def admissibleSetW (a : ℝ → ℝ) (M : ℝ) : Set (L2InvWeight a) :=
  Metric.closedBall (0 : L2InvWeight a) M

/-- Definitional characterization of `admissibleSetW`. -/
theorem admissibleSetW_def (a : ℝ → ℝ) (M : ℝ) :
    admissibleSetW a M = Metric.closedBall (0 : L2InvWeight a) M := by
  unfold admissibleSetW; rfl

/-- Membership characterization for `admissibleSetW`. -/
@[simp, grind =]
theorem mem_admissibleSetW_iff {a : ℝ → ℝ} {M : ℝ} {f : L2InvWeight a} :
    f ∈ admissibleSetW a M ↔ ‖f‖ ≤ M := by
  rw [admissibleSetW_def, Metric.mem_closedBall, dist_zero_right]

/-- `admissibleSetW a M` is convex. -/
theorem admissibleSetW_convex (a : ℝ → ℝ) (M : ℝ) : Convex ℝ (admissibleSetW a M) :=
  convex_closedBall (0 : L2InvWeight a) M

/-- Unregularized misfit functional $J(f) = \frac{1}{2} \|\Psi f - u^\delta_T\|^2_{1/a}$. -/
def misfitFunctional (a : ℝ → ℝ) (ha : IsDegenerateWeight a) (T : ℝ)
    (uTδ f : L2InvWeight a) : ℝ :=
  (1 / 2 : ℝ) * ‖inputOutputOp ha T f - uTδ‖ ^ 2

/-- Simp evaluation of `misfitFunctional`. -/
@[simp]
theorem misfitFunctional_apply (a : ℝ → ℝ) (ha : IsDegenerateWeight a) (T : ℝ)
    (uTδ f : L2InvWeight a) :
    misfitFunctional a ha T uTδ f = (1 / 2 : ℝ) * ‖inputOutputOp ha T f - uTδ‖ ^ 2 := by
  unfold misfitFunctional; rfl

/-- Definitional characterization of `misfitFunctional`. -/
theorem misfitFunctional_def (a : ℝ → ℝ) (ha : IsDegenerateWeight a) (T : ℝ)
    (uTδ f : L2InvWeight a) :
    misfitFunctional a ha T uTδ f = (1 / 2 : ℝ) * ‖inputOutputOp ha T f - uTδ‖ ^ 2 :=
  misfitFunctional_apply a ha T uTδ f

/-- Tikhonov functional $J_\varepsilon(f) = J(f) + \frac{\varepsilon}{2} \|f\|^2_{1/a}$. -/
def tikhonovFunctional (a : ℝ → ℝ) (ha : IsDegenerateWeight a) (T ε : ℝ)
    (uTδ f : L2InvWeight a) : ℝ :=
  misfitFunctional a ha T uTδ f + (ε / 2 : ℝ) * ‖f‖ ^ 2

/-- Simp evaluation of `tikhonovFunctional`. -/
@[simp]
theorem tikhonovFunctional_apply (a : ℝ → ℝ) (ha : IsDegenerateWeight a) (T ε : ℝ)
    (uTδ f : L2InvWeight a) :
    tikhonovFunctional a ha T ε uTδ f =
      misfitFunctional a ha T uTδ f + (ε / 2 : ℝ) * ‖f‖ ^ 2 := by
  unfold tikhonovFunctional; rfl

/-- Definitional characterization of `tikhonovFunctional`. -/
theorem tikhonovFunctional_def (a : ℝ → ℝ) (ha : IsDegenerateWeight a) (T ε : ℝ)
    (uTδ f : L2InvWeight a) :
    tikhonovFunctional a ha T ε uTδ f =
      misfitFunctional a ha T uTδ f + (ε / 2 : ℝ) * ‖f‖ ^ 2 :=
  tikhonovFunctional_apply a ha T ε uTδ f

/-- Fr\'echet gradient $\Psi^* (\Psi f - u^\delta_T)$ of `misfitFunctional`. -/
def misfitGrad (a : ℝ → ℝ) (ha : IsDegenerateWeight a) (T : ℝ)
    (uTδ f : L2InvWeight a) : L2InvWeight a :=
  inputOutputOp ha T (inputOutputOp ha T f - uTδ)

/-- Simp evaluation of `misfitGrad`. -/
@[simp]
theorem misfitGrad_apply (a : ℝ → ℝ) (ha : IsDegenerateWeight a) (T : ℝ)
    (uTδ f : L2InvWeight a) :
    misfitGrad a ha T uTδ f = inputOutputOp ha T (inputOutputOp ha T f - uTδ) := by
  unfold misfitGrad; rfl

/-- Definitional characterization of `misfitGrad`. -/
theorem misfitGrad_def (a : ℝ → ℝ) (ha : IsDegenerateWeight a) (T : ℝ)
    (uTδ f : L2InvWeight a) :
    misfitGrad a ha T uTδ f = inputOutputOp ha T (inputOutputOp ha T f - uTδ) :=
  misfitGrad_apply a ha T uTδ f

/-- The initial-time trace $\psi(\cdot, 0)$ of the weak adjoint solution `\eqref{eq1to5}` with
final datum $\Psi f - u^\delta_T$ equals `misfitGrad a ha T uTδ f`. -/
theorem weakAdjointSol_zero_eq_misfitGrad {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 < T) {uTδ f : L2InvWeight a} {ψ : WeakSpaceTimeH1 a T}
    (hψ : IsWeakAdjointSol a hT ψ (inputOutputOp ha T f - uTδ)) :
    ψ.uCont ⟨0, left_mem_Icc.mpr hT.le⟩ = misfitGrad a ha T uTδ f := by
  have hsg := weakAdjointSol_eq_semigroup ha hT hψ ⟨0, left_mem_Icc.mpr hT.le⟩
  simpa only [sub_zero, ← inputOutputOp_apply ha T, ← misfitGrad_apply] using hsg

private theorem scaled_norm_sq_hasFDerivAt {a : ℝ → ℝ}
    (L Lstar : L2InvWeight a →L[ℝ] L2InvWeight a)
    (hsa : ∀ x y : L2InvWeight a, ⟪L x, y⟫_ℝ = ⟪x, Lstar y⟫_ℝ)
    (c : ℝ) (y f : L2InvWeight a) :
    HasFDerivAt (fun g : L2InvWeight a ↦ (c / 2 : ℝ) * ‖L g - y‖ ^ 2)
      (innerSL ℝ (c • Lstar (L f - y))) f := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hid : ∀ h : L2InvWeight a,
      (c / 2 : ℝ) * ‖L (f + h) - y‖ ^ 2 - (c / 2 : ℝ) * ‖L f - y‖ ^ 2 -
          innerSL ℝ (c • Lstar (L f - y)) h =
        (c / 2 : ℝ) * ‖L h‖ ^ 2 := fun h ↦ by
    have hsplit : L (f + h) - y = (L f - y) + L h := by rw [map_add]; abel
    have h_in : ⟪Lstar (L f - y), h⟫_ℝ = ⟪L f - y, L h⟫_ℝ :=
      (real_inner_comm _ _).trans ((hsa h (L f - y)).symm.trans (real_inner_comm _ _))
    rw [hsplit, norm_add_sq_real, innerSL_apply_apply, real_inner_smul_left, h_in]; ring
  simp_rw [hid, Asymptotics.isLittleO_iff]
  intro ε hε
  have hK : 0 < (|c| * ‖L‖ ^ 2 + 1) / 2 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : L2InvWeight a) (div_pos hε hK)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖L h‖), Real.norm_eq_abs, abs_div, abs_two]
  have hsq : ‖L h‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖h‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm h) 2).trans_eq (mul_pow _ _ _)
  have hm : (|c| * ‖L‖ ^ 2 + 1) / 2 * ‖h‖ < ε := by
    have := mul_lt_mul_of_pos_left hh hK; rwa [mul_div_cancel₀ _ hK.ne'] at this
  have h2 : |c| / 2 * ‖L‖ ^ 2 ≤ (|c| * ‖L‖ ^ 2 + 1) / 2 := by linarith
  calc |c| / 2 * ‖L h‖ ^ 2
      ≤ |c| / 2 * (‖L‖ ^ 2 * ‖h‖ ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (|c| / 2 * ‖L‖ ^ 2) * ‖h‖ ^ 2 := by ring
    _ ≤ ((|c| * ‖L‖ ^ 2 + 1) / 2) * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    _ = ((|c| * ‖L‖ ^ 2 + 1) / 2 * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hm.le (norm_nonneg _)

/-- Fr\'echet differentiability of `misfitFunctional` with explicit gradient `misfitGrad`. -/
theorem misfitFunctional_hasFDerivAt_grad {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 ≤ T) (uTδ f : L2InvWeight a) :
    HasFDerivAt (misfitFunctional a ha T uTδ) (innerSL ℝ (misfitGrad a ha T uTδ f)) f := by
  have hsa : ∀ x y : L2InvWeight a, ⟪inputOutputOp ha T x, y⟫_ℝ = ⟪x, inputOutputOp ha T y⟫_ℝ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (inputOutputOp_isSelfAdjoint ha hT)
  have hder := scaled_norm_sq_hasFDerivAt (inputOutputOp ha T) (inputOutputOp ha T) hsa 1 uTδ f
  rw [one_smul] at hder
  have hfun : (fun g : L2InvWeight a ↦ (1 / 2 : ℝ) * ‖inputOutputOp ha T g - uTδ‖ ^ 2) =
      misfitFunctional a ha T uTδ := by ext g; exact (misfitFunctional_apply a ha T uTδ g).symm
  rwa [hfun] at hder

/-- Fr\'echet differentiability `\eqref{34}` of `misfitFunctional` (`Identication_HJ.tex:685-703`):
the gradient at $f$ is $\psi(\cdot, 0; f)$, the initial trace of the weak adjoint solution. -/
theorem misfitFunctional_hasFDerivAt {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 < T) {uTδ f : L2InvWeight a} {ψ : WeakSpaceTimeH1 a T}
    (hψ : IsWeakAdjointSol a hT ψ (inputOutputOp ha T f - uTδ)) :
    HasFDerivAt (misfitFunctional a ha T uTδ)
      (innerSL ℝ (ψ.uCont ⟨0, left_mem_Icc.mpr hT.le⟩)) f := by
  rw [weakAdjointSol_zero_eq_misfitGrad ha hT hψ]
  exact misfitFunctional_hasFDerivAt_grad ha hT.le uTδ f

/-- Fr\'echet differentiability of the Tikhonov functional $J_\varepsilon$ with gradient
$\psi(\cdot, 0; f) + \varepsilon f$. -/
theorem tikhonovFunctional_hasFDerivAt {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 < T) (ε : ℝ) {uTδ f : L2InvWeight a} {ψ : WeakSpaceTimeH1 a T}
    (hψ : IsWeakAdjointSol a hT ψ (inputOutputOp ha T f - uTδ)) :
    HasFDerivAt (tikhonovFunctional a ha T ε uTδ)
      (innerSL ℝ (ψ.uCont ⟨0, left_mem_Icc.mpr hT.le⟩ + ε • f)) f := by
  let hid := ContinuousLinearMap.id ℝ (L2InvWeight a)
  have hpen := scaled_norm_sq_hasFDerivAt hid hid (fun _ _ ↦ rfl) ε 0 f
  simp only [hid, ContinuousLinearMap.id_apply, sub_zero] at hpen
  have hsum := (misfitFunctional_hasFDerivAt ha hT hψ).add hpen
  have hlin : innerSL ℝ (ψ.uCont ⟨0, left_mem_Icc.mpr hT.le⟩) + innerSL ℝ (ε • f) =
      innerSL ℝ (ψ.uCont ⟨0, left_mem_Icc.mpr hT.le⟩ + ε • f) := by ext h; simp
  have hfun : (misfitFunctional a ha T uTδ + fun g : L2InvWeight a ↦ (ε / 2 : ℝ) * ‖g‖ ^ 2) =
      tikhonovFunctional a ha T ε uTδ := by
    ext g; exact (tikhonovFunctional_apply a ha T ε uTδ g).symm
  rwa [hlin, hfun] at hsum

/-- The misfit gradient `misfitGrad` is 1-Lipschitz (`Identication_HJ.tex:750-753`). -/
theorem misfitGrad_lipschitz {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (T : ℝ)
    (uTδ f δf : L2InvWeight a) :
    ‖misfitGrad a ha T uTδ (f + δf) - misfitGrad a ha T uTδ f‖ ≤ ‖δf‖ := by
  have hdiff : misfitGrad a ha T uTδ (f + δf) - misfitGrad a ha T uTδ f =
      inputOutputOp ha T (inputOutputOp ha T δf) := by
    simp only [misfitGrad_apply, map_add, map_sub]; abel
  have hstep : ∀ x : L2InvWeight a, ‖inputOutputOp ha T x‖ ≤ ‖x‖ := fun x ↦
    ((inputOutputOp ha T).le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg x) (norm_inputOutputOp_le_one ha T))
  rw [hdiff]; exact (hstep (inputOutputOp ha T δf)).trans (hstep δf)

/-- Adjoint-solution phrasing of 1-Lipschitz continuity of the gradient
(`Identication_HJ.tex:750-753`). -/
theorem adjointGrad_lipschitz {a : ℝ → ℝ} (ha : IsDegenerateWeight a) {T : ℝ} (hT : 0 < T)
    {uTδ f δf : L2InvWeight a} {ψ₁ ψ₂ : WeakSpaceTimeH1 a T}
    (hψ₁ : IsWeakAdjointSol a hT ψ₁ (inputOutputOp ha T f - uTδ))
    (hψ₂ : IsWeakAdjointSol a hT ψ₂ (inputOutputOp ha T (f + δf) - uTδ)) :
    ‖ψ₂.uCont ⟨0, left_mem_Icc.mpr hT.le⟩ - ψ₁.uCont ⟨0, left_mem_Icc.mpr hT.le⟩‖ ≤ ‖δf‖ := by
  rw [weakAdjointSol_zero_eq_misfitGrad ha hT hψ₁, weakAdjointSol_zero_eq_misfitGrad ha hT hψ₂]
  exact misfitGrad_lipschitz ha T uTδ f δf

/-- Gradient monotonicity identity (`lemmaexi`, `Identication_HJ.tex:837-848`). -/
theorem misfitGrad_monotone_eq {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 ≤ T) (uTδ f δf : L2InvWeight a) :
    ⟪misfitGrad a ha T uTδ (f + δf) - misfitGrad a ha T uTδ f, δf⟫_ℝ =
      ‖inputOutputOp ha T δf‖ ^ 2 := by
  have hdiff : misfitGrad a ha T uTδ (f + δf) - misfitGrad a ha T uTδ f =
      inputOutputOp ha T (inputOutputOp ha T δf) := by
    simp only [misfitGrad_apply, map_add, map_sub]; abel
  have hsa : ∀ x y : L2InvWeight a, ⟪inputOutputOp ha T x, y⟫_ℝ = ⟪x, inputOutputOp ha T y⟫_ℝ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (inputOutputOp_isSelfAdjoint ha hT)
  rw [hdiff, hsa (inputOutputOp ha T δf) δf, real_inner_self_eq_norm_sq]

/-- Adjoint-solution phrasing of `lemmaexi` (`Identication_HJ.tex:837-848`). -/
theorem adjointGrad_monotone_eq {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 < T) {δf : L2InvWeight a}
    {δu δψ : WeakSpaceTimeH1 a T}
    (hδu : IsWeakLinearSol a hT δu δf)
    (hδψ : IsWeakAdjointSol a hT δψ (δu.uCont ⟨T, right_mem_Icc.mpr hT.le⟩)) :
    ⟪δψ.uCont ⟨0, left_mem_Icc.mpr hT.le⟩, δf⟫_ℝ =
      ‖δu.uCont ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 := by
  have huT := weakLinearSol_terminal_eq_inputOutputOp ha hT hδu
  have hψ0 := weakAdjointSol_eq_semigroup ha hT hδψ ⟨0, left_mem_Icc.mpr hT.le⟩
  rw [sub_zero, ← inputOutputOp_apply ha T, huT] at hψ0
  have hsa : ∀ x y : L2InvWeight a, ⟪inputOutputOp ha T x, y⟫_ℝ = ⟪x, inputOutputOp ha T y⟫_ℝ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (inputOutputOp_isSelfAdjoint ha hT.le)
  rw [hψ0, huT, hsa (inputOutputOp ha T δf) δf, real_inner_self_eq_norm_sq]

/-- `misfitFunctional` is convex on $L^2_{1/a}(0,1)$. -/
theorem misfitFunctional_convexOn (a : ℝ → ℝ) (ha : IsDegenerateWeight a) (T : ℝ)
    (uTδ : L2InvWeight a) :
    ConvexOn ℝ Set.univ (misfitFunctional a ha T uTδ) := by
  refine ⟨convex_univ, fun x _ y _ c d hc hd hcd ↦ ?_⟩
  simp only [misfitFunctional_apply, smul_eq_mul]
  let u : L2InvWeight a := inputOutputOp ha T x - uTδ
  let v : L2InvWeight a := inputOutputOp ha T y - uTδ
  have hcomb : inputOutputOp ha T (c • x + d • y) - uTδ = c • u + d • v := by
    have h1 : (c + d) • uTδ = uTδ := by rw [hcd, one_smul]
    simp only [u, v, map_add, map_smul, smul_sub]
    nth_rw 1 [← h1]; rw [add_smul, add_sub_add_comm]
  rw [hcomb]
  have hid : c * ‖u‖ ^ 2 + d * ‖v‖ ^ 2 - ‖c • u + d • v‖ ^ 2 = c * d * ‖u - v‖ ^ 2 := by
    rw [norm_add_sq_real (c • u) (d • v), norm_sub_sq_real u v, norm_smul, norm_smul,
      Real.norm_of_nonneg hc, Real.norm_of_nonneg hd, real_inner_smul_left, real_inner_smul_right]
    have hcd1 : c ^ 2 = c - c * d := by nlinarith
    have hcd2 : d ^ 2 = d - c * d := by nlinarith
    nlinarith
  have hnn : 0 ≤ c * d * ‖u - v‖ ^ 2 := by positivity
  change (1 / 2 : ℝ) * ‖c • u + d • v‖ ^ 2 ≤ _
  linarith

/-- `misfitFunctional` is norm-continuous on $L^2_{1/a}(0,1)$. -/
theorem misfitFunctional_continuous (a : ℝ → ℝ) (ha : IsDegenerateWeight a) (T : ℝ)
    (uTδ : L2InvWeight a) :
    Continuous (misfitFunctional a ha T uTδ) :=
  continuous_const.mul (((inputOutputOp ha T).continuous.sub continuous_const).norm.pow 2)

/-- Existence of a minimizer of `misfitFunctional` on the admissible ball `admissibleSetW a M`
(`Identication_HJ.tex:852-855`). -/
theorem misfit_minimizer_exists {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (T : ℝ)
    (uTδ : L2InvWeight a) {M : ℝ} (hM : 0 ≤ M) :
    ∃ f₀ ∈ admissibleSetW a M, IsMinOn (misfitFunctional a ha T uTδ) (admissibleSetW a M) f₀ := by
  let Jw : WeakSpace ℝ (L2InvWeight a) → ℝ :=
    fun w ↦ misfitFunctional a ha T uTδ ((toWeakSpace ℝ (L2InvWeight a)).symm w)
  have hJw_lsc : LowerSemicontinuous Jw :=
    (misfitFunctional_convexOn a ha T uTδ).quasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm
      (misfitFunctional_continuous a ha T uTδ).lowerSemicontinuous
  let K : Set (WeakSpace ℝ (L2InvWeight a)) := toWeakSpace ℝ (L2InvWeight a) '' admissibleSetW a M
  have hK_ne : K.Nonempty := ⟨toWeakSpace ℝ (L2InvWeight a) 0, 0,
    mem_admissibleSetW_iff.mpr (by simp [hM]), rfl⟩
  have hK_cpt : IsCompact K := InnerProductSpace.isCompact_toWeakSpace_closedBall 0 M
  obtain ⟨w₀, ⟨f₀, hf₀_mem, rfl⟩, hw₀_min⟩ :=
    (hJw_lsc.lowerSemicontinuousOn K).exists_isMinOn hK_ne hK_cpt
  refine ⟨f₀, hf₀_mem, fun f hf ↦ ?_⟩
  simpa only [Jw, LinearEquiv.symm_apply_apply, Set.mem_ofPred_eq] using
    @hw₀_min (toWeakSpace ℝ (L2InvWeight a) f) ⟨f, hf, rfl⟩

/-- Sufficient condition for uniqueness of a minimizer on a convex subset `W₀`
(`Identication_HJ.tex:857-861`, repaired with `f₁ ≠ f₂`). -/
theorem misfit_minimizer_unique_on_subset {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (T : ℝ)
    (uTδ : L2InvWeight a) {W₀ : Set (L2InvWeight a)} (hW₀_conv : Convex ℝ W₀)
    (hinj : ∀ f₁ ∈ W₀, ∀ f₂ ∈ W₀, f₁ ≠ f₂ → 0 < ‖inputOutputOp ha T (f₁ - f₂)‖ ^ 2)
    {f₁ f₂ : L2InvWeight a} (hf₁ : f₁ ∈ W₀) (hf₂ : f₂ ∈ W₀)
    (hmin₁ : IsMinOn (misfitFunctional a ha T uTδ) W₀ f₁)
    (hmin₂ : IsMinOn (misfitFunctional a ha T uTδ) W₀ f₂) :
    f₁ = f₂ := by
  by_contra hne
  let fmid : L2InvWeight a := (1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • f₂
  have hfmid_mem : fmid ∈ W₀ := hW₀_conv hf₁ hf₂ (by norm_num) (by norm_num) (by norm_num)
  let v₁ : L2InvWeight a := inputOutputOp ha T f₁ - uTδ
  let v₂ : L2InvWeight a := inputOutputOp ha T f₂ - uTδ
  have hmid_eq : inputOutputOp ha T fmid - uTδ = (1 / 2 : ℝ) • (v₁ + v₂) := by
    have h1 : (1 / 2 : ℝ) • uTδ + (1 / 2 : ℝ) • uTδ = uTδ := by rw [← add_smul]; norm_num
    simp only [fmid, v₁, v₂, map_add, map_smul, smul_add, smul_sub]
    nth_rw 1 [← h1]; rw [add_sub_add_comm]
  have hpara : ‖v₁ + v₂‖ ^ 2 + ‖v₁ - v₂‖ ^ 2 = 2 * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) :=
    parallelogram_law_with_norm ℝ v₁ v₂
  have hsub : v₁ - v₂ = inputOutputOp ha T (f₁ - f₂) := by simp only [v₁, v₂, map_sub]; abel
  have hJmid : misfitFunctional a ha T uTδ fmid =
      (1 / 2 : ℝ) * misfitFunctional a ha T uTδ f₁ +
        (1 / 2 : ℝ) * misfitFunctional a ha T uTδ f₂ -
        (1 / 8 : ℝ) * ‖inputOutputOp ha T (f₁ - f₂)‖ ^ 2 := by
    rw [misfitFunctional_apply, hmid_eq, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow,
      misfitFunctional_apply, misfitFunctional_apply, ← hsub]
    linarith
  have hle1 : misfitFunctional a ha T uTδ f₁ ≤ misfitFunctional a ha T uTδ fmid := hmin₁ hfmid_mem
  have hle2 : misfitFunctional a ha T uTδ f₂ ≤ misfitFunctional a ha T uTδ fmid := hmin₂ hfmid_mem
  linarith [hinj f₁ hf₁ f₂ hf₂ hne]

/-- Uniqueness of the minimizer of `misfitFunctional` on `admissibleSetW a M` for `T > 0`. -/
theorem misfit_minimizer_unique {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 < T) (uTδ : L2InvWeight a) (M : ℝ)
    {f₁ f₂ : L2InvWeight a} (hf₁ : f₁ ∈ admissibleSetW a M) (hf₂ : f₂ ∈ admissibleSetW a M)
    (hmin₁ : IsMinOn (misfitFunctional a ha T uTδ) (admissibleSetW a M) f₁)
    (hmin₂ : IsMinOn (misfitFunctional a ha T uTδ) (admissibleSetW a M) f₂) :
    f₁ = f₂ :=
  misfit_minimizer_unique_on_subset ha T uTδ (admissibleSetW_convex a M)
    (fun g₁ _ g₂ _ hne ↦ sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hne (sub_eq_zero.mp
      ((inputOutputOp_injective ha hT) (by rw [h0, map_zero])))))
    hf₁ hf₂ hmin₁ hmin₂

/-- Existence and uniqueness of the quasi-solution (minimizer of `misfitFunctional` on
`admissibleSetW a M`) for `T > 0` and `M ≥ 0`. -/
theorem existsUnique_misfit_minimizer {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 < T) (uTδ : L2InvWeight a) {M : ℝ} (hM : 0 ≤ M) :
    ∃! f₀, f₀ ∈ admissibleSetW a M ∧
      IsMinOn (misfitFunctional a ha T uTδ) (admissibleSetW a M) f₀ := by
  obtain ⟨f₀, hf₀_mem, hf₀_min⟩ := misfit_minimizer_exists ha T uTδ hM
  exact ⟨f₀, ⟨hf₀_mem, hf₀_min⟩, fun f₁ ⟨hf₁_mem, hf₁_min⟩ ↦
    misfit_minimizer_unique ha hT uTδ M hf₁_mem hf₀_mem hf₁_min hf₀_min⟩

end CostFunctionalAndMinimizers

end Papers.arxiv_2603_09509
