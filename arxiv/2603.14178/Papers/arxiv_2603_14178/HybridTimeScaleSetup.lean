module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hafida Abbas, Abdelhalim Azzouz, Gauhar
   Rahman, Khidir Shaib Mohamed, "A fractional variational problem on a continuous-discrete time
   scale: coercivity and weak solvability", arXiv:2603.14178v2, https://arxiv.org/abs/2603.14178.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».arxiv_2603_14178.Variational

/-!
# Hybrid Time Scale Setup on $\mathbb{T} = [0, 1] \cup \{2, 3\}$ (Section 5.1)

This module sets up the two-node specialization $\mathbb{T} = [0, 1] \cup \{2, 3\}$ ($N = 2$) from
Section 5.1 of Hafida Abbas, Abdelhalim Azzouz, Gauhar Rahman, and Khidir Shaib Mohamed, *A
fractional variational problem on a continuous-discrete time scale: coercivity and weak
solvability* (`arXiv:2603.14178v2`), including the energy expansion `\eqref{eq:example-energy}`,
the forcing functional `\eqref{eq:example-functional}`, existence and uniqueness of the minimizer,
and the two-node bilinear form $\mathcal{B}_\alpha$.

## Main declarations

- `Papers.«arxiv-2603.14178».timeScaleDomain`,
  `Papers.«arxiv-2603.14178».timeScaleDomain_eq`,
  `Papers.«arxiv-2603.14178».mkTimeScaleElement`,
  `Papers.«arxiv-2603.14178».timeScaleEnergy`,
  `Papers.«arxiv-2603.14178».hybridEnergy_eq_timeScaleEnergy`,
  `Papers.«arxiv-2603.14178».hybridEnergy_mkTimeScaleElement`,
  `Papers.«arxiv-2603.14178».norm_sq_mkTimeScaleElement_toHybridL2`.
- `Papers.«arxiv-2603.14178».timeScaleSource`,
  `Papers.«arxiv-2603.14178».hybridL2Equiv_timeScaleSource`,
  `Papers.«arxiv-2603.14178».timeScaleFunctional`,
  `Papers.«arxiv-2603.14178».timeScaleFunctional_eq_explicit`,
  `Papers.«arxiv-2603.14178».example_existsUnique_minimizer`.
- `Papers.«arxiv-2603.14178».timeScaleBilin`,
  `Papers.«arxiv-2603.14178».timeScaleBilin_def`,
  `Papers.«arxiv-2603.14178».hybridBilin_eq_timeScaleBilin`.

## Source correspondence

Formalizes Section 5.1 (`\eqref{eq:example-energy}` and `\eqref{eq:example-functional}`, lines
774–796 of `A_non_local_transmission.tex`) and the bilinear form $\mathcal{B}_\alpha$ of Hafida
Abbas, Abdelhalim Azzouz, Gauhar Rahman, and Khidir Shaib Mohamed, *A fractional variational
problem on a continuous-discrete time scale: coercivity and weak solvability*
(`arXiv:2603.14178v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_14178

open MeasureTheory
open scoped ENNReal InnerProductSpace

/-! ### 1. The hybrid time scale $\mathbb{T} = [0, 1] \cup \{2, 3\}$ and energy space (Section 5.1)
-/

/-- The concrete hybrid time scale $\mathbb{T} = [0, 1] \cup \{2, 3\}$ (`hybridDomain 2`). -/
def timeScaleDomain : Set ℝ := hybridDomain 2

theorem timeScaleDomain_eq : timeScaleDomain = Set.Icc (0 : ℝ) 1 ∪ {(2 : ℝ), (3 : ℝ)} := by
  unfold timeScaleDomain
  rw [hybridDomain_def, hybridDiscretePhase_def, hybridDiscreteNodes_two]
  ext x
  simp

/-- Constructor identifying a triple $(v, a, b)$ with an element of
$\mathcal{H}_\alpha(\mathbb{T}) = \mathrm{HybridSpace}\ 2\ \alpha$. -/
def mkTimeScaleElement (α : ℝ) (v : GagliardoH α (Set.Ioo (0 : ℝ) 1)) (a b : ℝ) :
    HybridSpace 2 α :=
  ⟨v, WithLp.toLp 2 ![a, b]⟩

@[simp]
theorem mkTimeScaleElement_cont (α : ℝ) (v : GagliardoH α (Set.Ioo (0 : ℝ) 1)) (a b : ℝ) :
    (mkTimeScaleElement α v a b).cont = v := by
  unfold mkTimeScaleElement; rfl

@[simp]
theorem mkTimeScaleElement_disc (α : ℝ) (v : GagliardoH α (Set.Ioo (0 : ℝ) 1)) (a b : ℝ) :
    (mkTimeScaleElement α v a b).disc = WithLp.toLp 2 ![a, b] := by
  unfold mkTimeScaleElement; rfl

@[simp]
theorem mkTimeScaleElement_coeff_two (α : ℝ) (v : GagliardoH α (Set.Ioo (0 : ℝ) 1)) (a b : ℝ) :
    (mkTimeScaleElement α v a b).coeff 2 = a := by
  have h := (mkTimeScaleElement α v a b).coeff_hybridNodeNat (0 : Fin 2)
  have h2 : hybridNodeNat (0 : Fin 2) = 2 := by rw [hybridNodeNat_def]; norm_num
  rw [h2] at h
  simpa [mkTimeScaleElement] using h

@[simp]
theorem mkTimeScaleElement_coeff_three (α : ℝ) (v : GagliardoH α (Set.Ioo (0 : ℝ) 1)) (a b : ℝ) :
    (mkTimeScaleElement α v a b).coeff 3 = b := by
  have h := (mkTimeScaleElement α v a b).coeff_hybridNodeNat (1 : Fin 2)
  have h3 : hybridNodeNat (1 : Fin 2) = 3 := by rw [hybridNodeNat_def]; norm_num
  rw [h3] at h
  simpa [mkTimeScaleElement] using h

/-- Explicit hybrid energy (`\eqref{eq:example-energy}`, lines 628–639) for $u = (v, a, b)$ on
$\mathbb{T} = [0, 1] \cup \{2, 3\}$. -/
def timeScaleEnergy (α : ℝ) (v : GagliardoH α (Set.Ioo (0 : ℝ) 1)) (a b : ℝ) : ℝ :=
  gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1) v +
    2 * (∫ x in Set.Ioo (0 : ℝ) 1,
      |a - (v.toLp : ℝ → ℝ) x| ^ 2 / |(2 : ℝ) - x| ^ (1 + 2 * α)) +
    2 * (∫ x in Set.Ioo (0 : ℝ) 1,
      |b - (v.toLp : ℝ → ℝ) x| ^ 2 / |(3 : ℝ) - x| ^ (1 + 2 * α)) +
    2 * |a - b| ^ 2

theorem timeScaleEnergy_def (α : ℝ) (v : GagliardoH α (Set.Ioo (0 : ℝ) 1)) (a b : ℝ) :
    timeScaleEnergy α v a b =
      gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1) v +
        2 * (∫ x in Set.Ioo (0 : ℝ) 1,
          |a - (v.toLp : ℝ → ℝ) x| ^ 2 / |(2 : ℝ) - x| ^ (1 + 2 * α)) +
        2 * (∫ x in Set.Ioo (0 : ℝ) 1,
          |b - (v.toLp : ℝ → ℝ) x| ^ 2 / |(3 : ℝ) - x| ^ (1 + 2 * α)) +
        2 * |a - b| ^ 2 := by
  unfold timeScaleEnergy; rfl

/-- Explicit expansion (`\eqref{eq:example-energy}`) of `hybridEnergy α u` for any
$u \in \mathcal{H}_\alpha(\mathbb{T})$ on $\mathbb{T} = [0, 1] \cup \{2, 3\}$. -/
theorem hybridEnergy_eq_timeScaleEnergy (α : ℝ) (u : HybridSpace 2 α) :
    hybridEnergy α u = timeScaleEnergy α u.cont (u.coeff 2) (u.coeff 3) := by
  rw [hybridEnergy_decomposition_nodes, hybridDiscreteNodes_two, timeScaleEnergy_def]
  have hcd : (∑ k ∈ ({2, 3} : Finset ℕ),
        ∫ x in Set.Ioo (0 : ℝ) 1,
          |u.coeff k - (u.cont.toLp : ℝ → ℝ) x| ^ 2 / |(k : ℝ) - x| ^ (1 + 2 * α)) =
      (∫ x in Set.Ioo (0 : ℝ) 1,
          |u.coeff 2 - (u.cont.toLp : ℝ → ℝ) x| ^ 2 / |(2 : ℝ) - x| ^ (1 + 2 * α)) +
        ∫ x in Set.Ioo (0 : ℝ) 1,
          |u.coeff 3 - (u.cont.toLp : ℝ → ℝ) x| ^ 2 / |(3 : ℝ) - x| ^ (1 + 2 * α) := by
    rw [Finset.sum_pair (by decide)]
    norm_num
  have hdd : (∑ p ∈ (({2, 3} : Finset ℕ) ×ˢ ({2, 3} : Finset ℕ)).filter (fun p ↦ p.1 ≠ p.2),
        |u.coeff p.1 - u.coeff p.2| ^ 2 / |(p.1 : ℝ) - (p.2 : ℝ)| ^ (1 + 2 * α)) =
      2 * |u.coeff 2 - u.coeff 3| ^ 2 := by
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, not_false_eq_true,
      Nat.reduceEqDiff, Nat.cast_ofNat, zero_add, add_zero]
    have h23 : |(2 : ℝ) - (3 : ℝ)| = 1 := by norm_num
    have h32 : |(3 : ℝ) - (2 : ℝ)| = 1 := by norm_num
    rw [h23, h32, Real.one_rpow, div_one, div_one, abs_sub_comm (u.coeff 3) (u.coeff 2)]
    ring
  rw [hcd, hdd]
  ring

/-- Equation `\eqref{eq:example-energy}` for $u = (v, a, b)$. -/
theorem hybridEnergy_mkTimeScaleElement (α : ℝ) (v : GagliardoH α (Set.Ioo (0 : ℝ) 1)) (a b : ℝ) :
    hybridEnergy α (mkTimeScaleElement α v a b) = timeScaleEnergy α v a b := by
  rw [hybridEnergy_eq_timeScaleEnergy, mkTimeScaleElement_cont, mkTimeScaleElement_coeff_two,
    mkTimeScaleElement_coeff_three]

/-- Equation (line 654): $\|(v, a, b)\|_{L^2(\mu)}^2 = \int_0^1 |v(x)|^2\,dx + a^2 + b^2$. -/
theorem norm_sq_mkTimeScaleElement_toHybridL2 (α : ℝ) (v : GagliardoH α (Set.Ioo (0 : ℝ) 1))
    (a b : ℝ) :
    ‖(mkTimeScaleElement α v a b).toHybridL2‖ ^ 2 = ‖v.toLp‖ ^ 2 + a ^ 2 + b ^ 2 := by
  rw [HybridSpace.norm_sq_toHybridL2, mkTimeScaleElement_cont]
  dsimp only [mkTimeScaleElement]
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sq_abs]
  ring

/-! ### 2. The variational problem on $\mathbb{T} = [0, 1] \cup \{2, 3\}$ (Section 5.1) -/

/-- Source datum $f \in L^2(\mathbb{T}, \mu)$ built from $f_0 \in L^2(0, 1)$ and
$F, G \in \mathbb{R}$. -/
def timeScaleSource (f₀ : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)))
    (F G : ℝ) : Lp ℝ 2 (hybridMeasure 2) :=
  (hybridL2Equiv 2).symm (WithLp.toLp 2 (f₀, WithLp.toLp 2 ![F, G]))

theorem timeScaleSource_def
    (f₀ : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) (F G : ℝ) :
    timeScaleSource f₀ F G =
      (hybridL2Equiv 2).symm (WithLp.toLp 2 (f₀, WithLp.toLp 2 ![F, G])) := by
  unfold timeScaleSource; rfl

@[simp]
theorem hybridL2Equiv_timeScaleSource
    (f₀ : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) (F G : ℝ) :
    hybridL2Equiv 2 (timeScaleSource f₀ F G) = WithLp.toLp 2 (f₀, WithLp.toLp 2 ![F, G]) :=
  (hybridL2Equiv 2).apply_symm_apply _

/-- The quadratic functional `\eqref{eq:example-functional}` on $\mathbb{T} = [0, 1] \cup \{2, 3\}$.
-/
def timeScaleFunctional (α lam : ℝ)
    (f₀ : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) (F G : ℝ)
    (u : HybridSpace 2 α) : ℝ :=
  hybridFunctional α lam (timeScaleSource f₀ F G) u

theorem timeScaleFunctional_def (α lam : ℝ)
    (f₀ : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) (F G : ℝ)
    (u : HybridSpace 2 α) :
    timeScaleFunctional α lam f₀ F G u =
      hybridFunctional α lam (timeScaleSource f₀ F G) u := by
  unfold timeScaleFunctional; rfl

/-- Explicit expansion of `timeScaleFunctional` (`\eqref{eq:example-functional}`, lines 789–793).
-/
theorem timeScaleFunctional_eq_explicit (α lam : ℝ)
    (f₀ : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) (F G : ℝ)
    (u : HybridSpace 2 α) :
    timeScaleFunctional α lam f₀ F G u =
      (1 / 2 : ℝ) * timeScaleEnergy α u.cont (u.coeff 2) (u.coeff 3) +
        (lam / 2) * (‖u.cont.toLp‖ ^ 2 + u.coeff 2 ^ 2 + u.coeff 3 ^ 2) -
        ((∫ x in Set.Ioo (0 : ℝ) 1, (f₀ : ℝ → ℝ) x * (u.cont.toLp : ℝ → ℝ) x) +
          F * u.coeff 2 + G * u.coeff 3) := by
  rw [timeScaleFunctional_def, hybridFunctional_eq_inner, hybridBilin_self,
    hybridEnergy_eq_timeScaleEnergy, real_inner_self_eq_norm_sq, u.norm_sq_toHybridL2,
    Fin.sum_univ_two, inner_hybridL2, hybridL2Equiv_timeScaleSource, L2.inner_def]
  have h2 : u.disc 0 = u.coeff 2 := by
    have h := u.coeff_hybridNodeNat (0 : Fin 2)
    have hn : hybridNodeNat (0 : Fin 2) = 2 := by rw [hybridNodeNat_def]; norm_num
    rw [hn] at h; exact h.symm
  have h3 : u.disc 1 = u.coeff 3 := by
    have h := u.coeff_hybridNodeNat (1 : Fin 2)
    have hn : hybridNodeNat (1 : Fin 2) = 3 := by rw [hybridNodeNat_def]; norm_num
    rw [hn] at h; exact h.symm
  have hfst : (hybridL2Equiv 2 u.toHybridL2).fst = u.cont.toLp := by
    rw [HybridSpace.toHybridL2_def, LinearIsometryEquiv.apply_symm_apply]; rfl
  have hsnd0 : (hybridL2Equiv 2 u.toHybridL2).snd 0 = u.disc 0 := by
    rw [HybridSpace.toHybridL2_def, LinearIsometryEquiv.apply_symm_apply]; rfl
  have hsnd1 : (hybridL2Equiv 2 u.toHybridL2).snd 1 = u.disc 1 := by
    rw [HybridSpace.toHybridL2_def, LinearIsometryEquiv.apply_symm_apply]; rfl
  rw [hfst, Fin.sum_univ_two, hsnd0, hsnd1, h2, h3]
  have hfst_f : (WithLp.toLp 2 (f₀, WithLp.toLp 2 ![F, G])).fst = f₀ := rfl
  have hs0 : (WithLp.toLp 2 (f₀, WithLp.toLp 2 ![F, G])).snd.ofLp 0 = F := rfl
  have hs1 : (WithLp.toLp 2 (f₀, WithLp.toLp 2 ![F, G])).snd.ofLp 1 = G := rfl
  rw [hfst_f, hs0, hs1]
  have hint_f : (∫ x in Set.Ioo (0 : ℝ) 1, ⟪(f₀ : ℝ → ℝ) x, (u.cont.toLp : ℝ → ℝ) x⟫_ℝ) =
      ∫ x in Set.Ioo (0 : ℝ) 1, (f₀ : ℝ → ℝ) x * (u.cont.toLp : ℝ → ℝ) x := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  rw [hint_f]
  simp only [sq_abs]
  ring

/-- Section 5.1 specialization of Theorem 3.2 (lines 794–796): for every $\alpha > 0$,
$\lambda > 0$, $f_0 \in L^2(0, 1)$, and $F, G \in \mathbb{R}$, the two-node minimization problem
admits a unique minimizer in $\mathcal{H}_\alpha(\mathbb{T})$. -/
theorem example_existsUnique_minimizer {α : ℝ} (hα : 0 < α)
    {lam : ℝ} (hlam : 0 < lam)
    (f₀ : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) (F G : ℝ) :
    ∃! u : HybridSpace 2 α,
      ∀ w : HybridSpace 2 α,
        timeScaleFunctional α lam f₀ F G u ≤ timeScaleFunctional α lam f₀ F G w := by
  simpa only [timeScaleFunctional_def, isMinimizer_iff] using
    existsUnique_minimizer (by decide : 1 ≤ 2) hα hlam (timeScaleSource f₀ F G)

/-! ### 3. Two-node bilinear form $\mathcal{B}_\alpha$ (Section 5.1) -/

/-- The bilinear form $\mathcal{B}_\alpha(u, \varphi)$ on $\mathbb{T} = [0, 1] \cup \{2, 3\}$.
-/
def timeScaleBilin (α : ℝ) (u φ : HybridSpace 2 α) : ℝ :=
  gagliardoBilin α (Set.Ioo (0 : ℝ) 1) u.cont φ.cont +
    2 * (∫ x in Set.Ioo (0 : ℝ) 1,
      (u.coeff 2 - (u.cont.toLp : ℝ → ℝ) x) * (φ.coeff 2 - (φ.cont.toLp : ℝ → ℝ) x) /
        |(2 : ℝ) - x| ^ (1 + 2 * α)) +
    2 * (∫ x in Set.Ioo (0 : ℝ) 1,
      (u.coeff 3 - (u.cont.toLp : ℝ → ℝ) x) * (φ.coeff 3 - (φ.cont.toLp : ℝ → ℝ) x) /
        |(3 : ℝ) - x| ^ (1 + 2 * α)) +
    2 * (u.coeff 2 - u.coeff 3) * (φ.coeff 2 - φ.coeff 3)

theorem timeScaleBilin_def (α : ℝ) (u φ : HybridSpace 2 α) :
    timeScaleBilin α u φ =
      gagliardoBilin α (Set.Ioo (0 : ℝ) 1) u.cont φ.cont +
        2 * (∫ x in Set.Ioo (0 : ℝ) 1,
          (u.coeff 2 - (u.cont.toLp : ℝ → ℝ) x) * (φ.coeff 2 - (φ.cont.toLp : ℝ → ℝ) x) /
            |(2 : ℝ) - x| ^ (1 + 2 * α)) +
        2 * (∫ x in Set.Ioo (0 : ℝ) 1,
          (u.coeff 3 - (u.cont.toLp : ℝ → ℝ) x) * (φ.coeff 3 - (φ.cont.toLp : ℝ → ℝ) x) /
            |(3 : ℝ) - x| ^ (1 + 2 * α)) +
        2 * (u.coeff 2 - u.coeff 3) * (φ.coeff 2 - φ.coeff 3) := by
  unfold timeScaleBilin; rfl

theorem hybridBilin_eq_timeScaleBilin (α : ℝ) (u φ : HybridSpace 2 α) :
    hybridBilin α u φ = timeScaleBilin α u φ := by
  rw [hybridBilin_decomposition, bilinCC_def, bilinCD_eq_sum_nodes, bilinDD_eq_sum_nodes,
    hybridDiscreteNodes_two, timeScaleBilin_def]
  have hcd : (∑ k ∈ ({2, 3} : Finset ℕ),
        ∫ x in Set.Ioo (0 : ℝ) 1,
          (u.coeff k - (u.cont.toLp : ℝ → ℝ) x) * (φ.coeff k - (φ.cont.toLp : ℝ → ℝ) x) /
            |(k : ℝ) - x| ^ (1 + 2 * α)) =
      (∫ x in Set.Ioo (0 : ℝ) 1,
          (u.coeff 2 - (u.cont.toLp : ℝ → ℝ) x) * (φ.coeff 2 - (φ.cont.toLp : ℝ → ℝ) x) /
            |(2 : ℝ) - x| ^ (1 + 2 * α)) +
        ∫ x in Set.Ioo (0 : ℝ) 1,
          (u.coeff 3 - (u.cont.toLp : ℝ → ℝ) x) * (φ.coeff 3 - (φ.cont.toLp : ℝ → ℝ) x) /
            |(3 : ℝ) - x| ^ (1 + 2 * α) := by
    rw [Finset.sum_pair (by decide)]
    norm_num
  have hdd : (∑ p ∈ (({2, 3} : Finset ℕ) ×ˢ ({2, 3} : Finset ℕ)).filter (fun p ↦ p.1 ≠ p.2),
        (u.coeff p.1 - u.coeff p.2) * (φ.coeff p.1 - φ.coeff p.2) /
          |(p.1 : ℝ) - (p.2 : ℝ)| ^ (1 + 2 * α)) =
      2 * (u.coeff 2 - u.coeff 3) * (φ.coeff 2 - φ.coeff 3) := by
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, not_false_eq_true,
      Nat.reduceEqDiff, Nat.cast_ofNat, zero_add, add_zero]
    have h23 : |(2 : ℝ) - (3 : ℝ)| = 1 := by norm_num
    have h32 : |(3 : ℝ) - (2 : ℝ)| = 1 := by norm_num
    rw [h23, h32, Real.one_rpow, div_one, div_one]
    ring
  rw [hcd, hdd]
  ring

end Papers.arxiv_2603_14178
