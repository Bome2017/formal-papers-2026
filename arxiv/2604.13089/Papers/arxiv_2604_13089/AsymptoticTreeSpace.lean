module

public import Papers.arxiv_2604_13089.LobachevskyGeometry
public import Papers.arxiv_2604_13089.NonstandardDecomposition
public import PaperLib.ModelTheory.Saturation.UltrapowerEquivalence
public import Mathlib.ModelTheory.DirectLimit

import Mathlib.Order.WellFoundedSet

/-!
# Asymptotic Space of the Lobachevsky Plane and Tree Space `F_M`

This module formalizes Section 4 of Alexander Shnirelman's paper *On the Structure of Asymptotic
Space of the Lobachevsky Plane* (`arXiv:2604.13089v1`, `main.tex:465–600`):
- **Nonstandard hyperbolic plane ${}^*\mathcal{H}$ and asymptotic space $\mathcal{H}_{0,M}$**
  (`main.tex:467–487`): polar points $(\rho, \varphi) \in {}^*[0, \infty) \times {}^*S^1$, rescaled
  asymptotic distance `(4.1)–(4.3)`, finite galaxy $Y = \{(\rho, \varphi) \mid \varepsilon \rho
  \text{ is finite}\}$, and metric quotient $\mathcal{H}_{0,M} = Y / {\approx}$
  (`HyperbolicAsympSpace`), together with agreement with `AsymptoticSpace` on ultrapowers.
- **Height function $g(\lambda)$ and tree space $\mathcal{F}_M$** (`main.tex:491–507, 571`):
  $g(\lambda) = \mathrm{st}(-\varepsilon \log |a_\lambda|)$ (`(4.4)`), branch height $\tilde{g}$
  (`(4.6)`), tree pseudometric $\delta((f_1, \lambda_1), (f_2, \lambda_2))$ (`(4.5)` & `(4.15)`),
  and metric quotient $\mathcal{F}_M$ (`AsymptoticTreeSpace`).

## Main declarations

- `Papers.«arxiv-2604.13089».NonstandardHyperbolicPoint`,
  `Papers.«arxiv-2604.13089».hyperbolicAsympDist`,
  `Papers.«arxiv-2604.13089».HyperbolicFiniteGalaxy`,
  `Papers.«arxiv-2604.13089».HyperbolicAsympSpace`: nonstandard hyperbolic plane and
  $\mathcal{H}_{0,M}$.
- `Papers.«arxiv-2604.13089».heightOfClass`,
  `Papers.«arxiv-2604.13089».AsymptoticFunctionData`,
  `Papers.«arxiv-2604.13089».treeBranchHeight`,
  `Papers.«arxiv-2604.13089».treePseudoDist`,
  `Papers.«arxiv-2604.13089».AsymptoticTreeSpace`: height function $g(\lambda)$ and space
  $\mathcal{F}_M$.

## Source correspondence

- `main.tex`, Section 4 (`Asymptotic space`, lines 465–600):
  equations `(4.1)–(4.15)`, Theorem 4.1 (`main.tex:509`), and Theorem 4.2 (`main.tex:593`).
-/

@[expose] public section

open ArchimedeanClass Ordinal Cardinal Filter FirstOrder FirstOrder.Language

namespace Papers.arxiv_2604_13089

/-! ### Nonstandard Hyperbolic Plane and Asymptotic Distance `(4.1)–(4.3)` (`main.tex:467–487`) -/

section HyperbolicGeometryNonstandard

variable (K : Type*) [LinearOrder K] [Field K] [IsOrderedRing K] [NonstandardRealExt K]

/-- Polar point $(\rho, \varphi) \in {}^*[0, \infty) \times {}^*S^1$ in the nonstandard
hyperbolic plane ${}^*\mathcal{H}$ (`main.tex:467`). -/
abbrev NonstandardHyperbolicPoint :=
  {p : K × NonstandardCircle K // 0 ≤ p.1}

/-- Exponential argument $e^{|\rho_1 - \rho_2|} + (1 - \cos(\varphi_1 - \varphi_2))
e^{\rho_1 + \rho_2}$ from equation `(4.1)` (`main.tex:476–481`). -/
noncomputable def hyperbolicStarDistArg (x₁ x₂ : NonstandardHyperbolicPoint K) : K :=
  NonstandardRealExt.starExp |x₁.1.1 - x₂.1.1| +
    (1 - NonstandardRealExt.starCos
      (circleLift K x₁.1.2 - circleLift K x₂.1.2)) *
      NonstandardRealExt.starExp (x₁.1.1 + x₂.1.1)

/-- Definitional unfolding of `hyperbolicStarDistArg`. -/
theorem hyperbolicStarDistArg_def (x₁ x₂ : NonstandardHyperbolicPoint K) :
    hyperbolicStarDistArg K x₁ x₂ =
      NonstandardRealExt.starExp |x₁.1.1 - x₂.1.1| +
        (1 - NonstandardRealExt.starCos
          (circleLift K x₁.1.2 - circleLift K x₂.1.2)) *
          NonstandardRealExt.starExp (x₁.1.1 + x₂.1.1) := rfl

theorem one_le_hyperbolicStarDistArg (x₁ x₂ : NonstandardHyperbolicPoint K) :
    1 ≤ hyperbolicStarDistArg K x₁ x₂ := by
  dsimp [hyperbolicStarDistArg]
  have h1 : 1 ≤ NonstandardRealExt.starExp |x₁.1.1 - x₂.1.1| := by
    rw [← NonstandardRealExt.starExp_zero]
    exact NonstandardRealExt.starExp_strictMono.monotone (abs_nonneg _)
  have h2 : 0 ≤ (1 - NonstandardRealExt.starCos
      (circleLift K x₁.1.2 - circleLift K x₂.1.2)) *
      NonstandardRealExt.starExp (x₁.1.1 + x₂.1.1) :=
    mul_nonneg (sub_nonneg.mpr (NonstandardRealExt.starCos_le_one _))
      (NonstandardRealExt.starExp_pos _).le
  linarith

theorem hyperbolicStarDistArg_self (x : NonstandardHyperbolicPoint K) :
    hyperbolicStarDistArg K x x = 1 := by
  simp [hyperbolicStarDistArg, NonstandardRealExt.starExp_zero, NonstandardRealExt.starCos_zero]

theorem hyperbolicStarDistArg_comm (x₁ x₂ : NonstandardHyperbolicPoint K) :
    hyperbolicStarDistArg K x₁ x₂ = hyperbolicStarDistArg K x₂ x₁ := by
  dsimp [hyperbolicStarDistArg]
  rw [abs_sub_comm, ← neg_sub (circleLift K x₁.1.2), NonstandardRealExt.starCos_neg,
    add_comm x₁.1.1 x₂.1.1]

/-- Rescaled asymptotic distance $\mathrm{st}({}^*d_\varepsilon(x_1, x_2))$ from equation `(4.1)`
(`main.tex:476`). -/
noncomputable def hyperbolicAsympDist (ε : K) (x₁ x₂ : NonstandardHyperbolicPoint K) : ℝ :=
  stdPart (ε * NonstandardRealExt.starLog (hyperbolicStarDistArg K x₁ x₂))

/-- Definitional unfolding of `hyperbolicAsympDist`. -/
theorem hyperbolicAsympDist_def (ε : K) (x₁ x₂ : NonstandardHyperbolicPoint K) :
    hyperbolicAsympDist K ε x₁ x₂ =
      stdPart (ε * NonstandardRealExt.starLog (hyperbolicStarDistArg K x₁ x₂)) := rfl

theorem hyperbolicAsympDist_self (ε : K) (x : NonstandardHyperbolicPoint K) :
    hyperbolicAsympDist K ε x x = 0 := by
  simp [hyperbolicAsympDist, hyperbolicStarDistArg_self, NonstandardRealExt.starLog_one]

theorem hyperbolicAsympDist_comm (ε : K) (x₁ x₂ : NonstandardHyperbolicPoint K) :
    hyperbolicAsympDist K ε x₁ x₂ = hyperbolicAsympDist K ε x₂ x₁ := by
  simp [hyperbolicAsympDist, hyperbolicStarDistArg_comm]

/-- Finite galaxy $Y = \{(\rho, \varphi) \in {}^*H \mid \varepsilon \cdot \rho \text{ is finite}\}$
(`main.tex:469`). -/
abbrev HyperbolicFiniteGalaxy (ε : K) : Type _ :=
  {x : NonstandardHyperbolicPoint K // 0 ≤ ArchimedeanClass.mk (ε * x.1.1)}

/-- For $x_1, x_2 \in Y$ and positive infinitesimal $\varepsilon$, the logarithmic distance
expression $\varepsilon \log(e^{|\rho_1 - \rho_2|} + \beta^2 e^{\rho_1 + \rho_2})$ is finite. -/
theorem finite_hyperbolicLogArg {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε)
    (x₁ x₂ : HyperbolicFiniteGalaxy K ε) :
    0 ≤ ArchimedeanClass.mk
      (ε * NonstandardRealExt.starLog (hyperbolicStarDistArg K x₁.1 x₂.1)) := by
  have harg_ge : 1 ≤ hyperbolicStarDistArg K x₁.1 x₂.1 := one_le_hyperbolicStarDistArg K x₁.1 x₂.1
  have harg_pos : 0 < hyperbolicStarDistArg K x₁.1 x₂.1 := zero_lt_one.trans_le harg_ge
  have hlog_nonneg : 0 ≤ NonstandardRealExt.starLog (hyperbolicStarDistArg K x₁.1 x₂.1) :=
    calc
      (0 : K) = NonstandardRealExt.starLog 1 := NonstandardRealExt.starLog_one.symm
      _ ≤ NonstandardRealExt.starLog (hyperbolicStarDistArg K x₁.1 x₂.1) :=
        NonstandardRealExt.starLog_le_starLog zero_lt_one harg_ge
  have harg_le : hyperbolicStarDistArg K x₁.1 x₂.1 ≤
      NonstandardRealExt.starExp (x₁.1.1.1 + x₂.1.1.1 + NonstandardRealExt.toReal 2) := by
    have habs_le : |x₁.1.1.1 - x₂.1.1.1| ≤ x₁.1.1.1 + x₂.1.1.1 := by
      rw [abs_le]
      constructor <;> linarith [x₁.1.2, x₂.1.2]
    have h1 : NonstandardRealExt.starExp |x₁.1.1.1 - x₂.1.1.1| ≤
        NonstandardRealExt.starExp (x₁.1.1.1 + x₂.1.1.1) :=
      NonstandardRealExt.starExp_strictMono.monotone habs_le
    have h2 : (1 - NonstandardRealExt.starCos
        (circleLift K x₁.1.1.2 - circleLift K x₂.1.1.2)) *
        NonstandardRealExt.starExp (x₁.1.1.1 + x₂.1.1.1) ≤
        2 * NonstandardRealExt.starExp (x₁.1.1.1 + x₂.1.1.1) := by
      refine mul_le_mul_of_nonneg_right ?_ (NonstandardRealExt.starExp_pos _).le
      linarith [NonstandardRealExt.neg_one_le_starCos
        (circleLift K x₁.1.1.2 - circleLift K x₂.1.1.2)]
    have h3 : (3 : K) ≤ NonstandardRealExt.starExp (NonstandardRealExt.toReal 2) := by
      rw [NonstandardRealExt.starExp_toReal]
      have hreal : (3 : ℝ) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp (2 : ℝ)
        linarith
      have h3_eq : (3 : K) = NonstandardRealExt.toReal (3 : ℝ) :=
        (map_ofNat NonstandardRealExt.toReal 3).symm
      rw [h3_eq]
      exact NonstandardRealExt.toReal.monotone' hreal
    calc
      hyperbolicStarDistArg K x₁.1 x₂.1
        ≤ 3 * NonstandardRealExt.starExp (x₁.1.1.1 + x₂.1.1.1) := by
          dsimp [hyperbolicStarDistArg]; linarith
      _ ≤ NonstandardRealExt.starExp (NonstandardRealExt.toReal 2) *
            NonstandardRealExt.starExp (x₁.1.1.1 + x₂.1.1.1) :=
          mul_le_mul_of_nonneg_right h3 (NonstandardRealExt.starExp_pos _).le
      _ = NonstandardRealExt.starExp (x₁.1.1.1 + x₂.1.1.1 + NonstandardRealExt.toReal 2) := by
          rw [← NonstandardRealExt.starExp_add, add_comm]
  have hlog_le : NonstandardRealExt.starLog (hyperbolicStarDistArg K x₁.1 x₂.1) ≤
      x₁.1.1.1 + x₂.1.1.1 + NonstandardRealExt.toReal 2 := by
    calc
      NonstandardRealExt.starLog (hyperbolicStarDistArg K x₁.1 x₂.1)
        ≤ NonstandardRealExt.starLog
            (NonstandardRealExt.starExp (x₁.1.1.1 + x₂.1.1.1 + NonstandardRealExt.toReal 2)) :=
          NonstandardRealExt.starLog_le_starLog harg_pos harg_le
      _ = x₁.1.1.1 + x₂.1.1.1 + NonstandardRealExt.toReal 2 :=
          NonstandardRealExt.starLog_starExp _
  have hub_fin : 0 ≤ ArchimedeanClass.mk
      (ε * (x₁.1.1.1 + x₂.1.1.1 + NonstandardRealExt.toReal 2)) := by
    rw [mul_add, mul_add]
    have h12 : 0 ≤ ArchimedeanClass.mk (ε * x₁.1.1.1 + ε * x₂.1.1.1) :=
      le_trans (le_min x₁.2 x₂.2) (min_le_mk_add _ _)
    have h3 : 0 ≤ ArchimedeanClass.mk (ε * NonstandardRealExt.toReal 2) := by
      rw [mk_mul]
      exact add_nonneg hε_inf.le (NonstandardRealExt.archimedeanClassMk_toReal_nonneg 2)
    exact le_trans (le_min h12 h3) (min_le_mk_add _ _)
  have h2_nn : (0 : K) ≤ NonstandardRealExt.toReal 2 := by
    rw [← map_zero NonstandardRealExt.toReal]
    exact NonstandardRealExt.toReal.monotone' (by norm_num : (0 : ℝ) ≤ 2)
  exact hub_fin.trans (mk_antitoneOn (mul_nonneg hε_pos.le hlog_nonneg)
    (mul_nonneg hε_pos.le (by linarith [x₁.1.2, x₂.1.2, h2_nn]))
    (mul_le_mul_of_nonneg_left hlog_le hε_pos.le))

/-- Equation `(4.3)` (`main.tex:486`): when
$\beta^2 = 1 - \cos(\varphi_1 - \varphi_2) = e^{-\Phi_\beta}$,
the asymptotic distance reduces to
$\mathrm{st}\,\max(\varepsilon|\rho_1 - \rho_2|,\, \varepsilon(\rho_1 + \rho_2 - \Phi_\beta))$. -/
theorem hyperbolicAsympDist_eq_max_of_one_sub_cos_eq {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) (x₁ x₂ : HyperbolicFiniteGalaxy K ε) {Φ : K}
    (hβ : 1 - NonstandardRealExt.starCos (circleLift K x₁.1.1.2 - circleLift K x₂.1.1.2) =
      NonstandardRealExt.starExp (-Φ)) :
    hyperbolicAsympDist K ε x₁.1 x₂.1 =
      max (stdPart (ε * |x₁.1.1.1 - x₂.1.1.1|))
        (stdPart (ε * (x₁.1.1.1 + x₂.1.1.1 - Φ))) := by
  let A := |x₁.1.1.1 - x₂.1.1.1|
  let B := x₁.1.1.1 + x₂.1.1.1 - Φ
  have harg_eq : hyperbolicStarDistArg K x₁.1 x₂.1 =
      NonstandardRealExt.starExp A + NonstandardRealExt.starExp B := by
    dsimp [hyperbolicStarDistArg, A, B]
    rw [hβ, ← NonstandardRealExt.starExp_add]
    ring_nf
  have hlb : NonstandardRealExt.starExp (max A B) ≤ hyperbolicStarDistArg K x₁.1 x₂.1 := by
    rw [harg_eq]
    rcases le_total A B with hAB | hBA
    · rw [max_eq_right hAB]
      exact le_add_of_nonneg_left (NonstandardRealExt.starExp_pos _).le
    · rw [max_eq_left hBA]
      exact le_add_of_nonneg_right (NonstandardRealExt.starExp_pos _).le
  have hub : hyperbolicStarDistArg K x₁.1 x₂.1 ≤
      NonstandardRealExt.starExp (max A B + NonstandardRealExt.toReal 1) := by
    rw [harg_eq]
    have hA : NonstandardRealExt.starExp A ≤ NonstandardRealExt.starExp (max A B) :=
      NonstandardRealExt.starExp_strictMono.monotone (le_max_left A B)
    have hB : NonstandardRealExt.starExp B ≤ NonstandardRealExt.starExp (max A B) :=
      NonstandardRealExt.starExp_strictMono.monotone (le_max_right A B)
    have h2 : (2 : K) ≤ NonstandardRealExt.starExp (NonstandardRealExt.toReal 1) := by
      rw [NonstandardRealExt.starExp_toReal]
      have hreal : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      have h2_eq : (2 : K) = NonstandardRealExt.toReal (2 : ℝ) :=
        (map_ofNat NonstandardRealExt.toReal 2).symm
      rw [h2_eq]
      exact NonstandardRealExt.toReal.monotone' hreal
    calc
      NonstandardRealExt.starExp A + NonstandardRealExt.starExp B
        ≤ 2 * NonstandardRealExt.starExp (max A B) := by linarith
      _ ≤ NonstandardRealExt.starExp (NonstandardRealExt.toReal 1) *
            NonstandardRealExt.starExp (max A B) :=
          mul_le_mul_of_nonneg_right h2 (NonstandardRealExt.starExp_pos _).le
      _ = NonstandardRealExt.starExp (max A B + NonstandardRealExt.toReal 1) := by
          rw [← NonstandardRealExt.starExp_add, add_comm]
  have hlog_lb : ε * max A B ≤
      ε * NonstandardRealExt.starLog (hyperbolicStarDistArg K x₁.1 x₂.1) := by
    refine mul_le_mul_of_nonneg_left ?_ hε_pos.le
    calc
      max A B = NonstandardRealExt.starLog (NonstandardRealExt.starExp (max A B)) :=
        (NonstandardRealExt.starLog_starExp _).symm
      _ ≤ NonstandardRealExt.starLog (hyperbolicStarDistArg K x₁.1 x₂.1) :=
        NonstandardRealExt.starLog_le_starLog (NonstandardRealExt.starExp_pos _) hlb
  have hlog_ub : ε * NonstandardRealExt.starLog (hyperbolicStarDistArg K x₁.1 x₂.1) ≤
      ε * max A B + ε * NonstandardRealExt.toReal 1 := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hε_pos.le
    have harg_pos : 0 < hyperbolicStarDistArg K x₁.1 x₂.1 :=
      zero_lt_one.trans_le (one_le_hyperbolicStarDistArg K x₁.1 x₂.1)
    calc
      NonstandardRealExt.starLog (hyperbolicStarDistArg K x₁.1 x₂.1)
        ≤ NonstandardRealExt.starLog
            (NonstandardRealExt.starExp (max A B + NonstandardRealExt.toReal 1)) :=
          NonstandardRealExt.starLog_le_starLog harg_pos hub
      _ = max A B + NonstandardRealExt.toReal 1 := NonstandardRealExt.starLog_starExp _
  have hmax_fin : 0 ≤ ArchimedeanClass.mk (ε * max A B) := by
    have h1 := finite_hyperbolicLogArg K hε_pos hε_inf x₁ x₂
    have h2 : 0 ≤ ArchimedeanClass.mk (ε * NonstandardRealExt.toReal 1) := by
      rw [mk_mul]
      exact add_nonneg hε_inf.le (NonstandardRealExt.archimedeanClassMk_toReal_nonneg 1)
    have hsum : 0 ≤ ArchimedeanClass.mk
        (ε * NonstandardRealExt.starLog (hyperbolicStarDistArg K x₁.1 x₂.1) +
          ε * NonstandardRealExt.toReal 1) :=
      le_trans (le_min h1 h2) (min_le_mk_add _ _)
    have h1_nn : (0 : K) ≤ NonstandardRealExt.toReal 1 := by
      rw [← map_zero NonstandardRealExt.toReal]
      exact NonstandardRealExt.toReal.monotone' zero_le_one
    have hle1 : ε * max A B ≤
        ε * NonstandardRealExt.starLog (hyperbolicStarDistArg K x₁.1 x₂.1) +
          ε * NonstandardRealExt.toReal 1 :=
      hlog_lb.trans (le_add_of_nonneg_right (mul_nonneg hε_pos.le h1_nn))
    have hnn : 0 ≤ ε * max A B :=
      mul_nonneg hε_pos.le ((abs_nonneg _).trans (le_max_left A B))
    have hlog_nn : 0 ≤ NonstandardRealExt.starLog (hyperbolicStarDistArg K x₁.1 x₂.1) :=
      calc
        (0 : K) = NonstandardRealExt.starLog 1 := NonstandardRealExt.starLog_one.symm
        _ ≤ NonstandardRealExt.starLog (hyperbolicStarDistArg K x₁.1 x₂.1) :=
          NonstandardRealExt.starLog_le_starLog zero_lt_one
            (one_le_hyperbolicStarDistArg K x₁.1 x₂.1)
    exact hsum.trans (mk_antitoneOn hnn
      (add_nonneg (mul_nonneg hε_pos.le hlog_nn) (mul_nonneg hε_pos.le h1_nn)) hle1)
  have hinf_one : stdPart (ε * NonstandardRealExt.toReal 1) = 0 := by
    apply stdPart_eq_zero.mpr
    rw [mk_mul]
    exact (add_pos_of_pos_of_nonneg hε_inf
      (NonstandardRealExt.archimedeanClassMk_toReal_nonneg 1)).ne'
  have hst_eq : stdPart (ε * NonstandardRealExt.starLog (hyperbolicStarDistArg K x₁.1 x₂.1)) =
      stdPart (ε * max A B) := by
    have h1 := stdPart_monotoneOn hmax_fin (finite_hyperbolicLogArg K hε_pos hε_inf x₁ x₂) hlog_lb
    have hsum_fin : 0 ≤ ArchimedeanClass.mk (ε * max A B + ε * NonstandardRealExt.toReal 1) := by
      have h2 : 0 ≤ ArchimedeanClass.mk (ε * NonstandardRealExt.toReal 1) := by
        rw [mk_mul]
        exact add_nonneg hε_inf.le (NonstandardRealExt.archimedeanClassMk_toReal_nonneg 1)
      exact le_trans (le_min hmax_fin h2) (min_le_mk_add _ _)
    have h2 := stdPart_monotoneOn (finite_hyperbolicLogArg K hε_pos hε_inf x₁ x₂) hsum_fin hlog_ub
    rw [stdPart_add hmax_fin (by
      rw [mk_mul]
      exact add_nonneg hε_inf.le (NonstandardRealExt.archimedeanClassMk_toReal_nonneg 1)),
      hinf_one, add_zero] at h2
    exact le_antisymm h2 h1
  have hmax_mul : ε * max A B = max (ε * A) (ε * B) := by
    rcases le_total A B with hAB | hBA
    · rw [max_eq_right hAB, max_eq_right (mul_le_mul_of_nonneg_left hAB hε_pos.le)]
    · rw [max_eq_left hBA, max_eq_left (mul_le_mul_of_nonneg_left hBA hε_pos.le)]
  dsimp [hyperbolicAsympDist]
  rw [hst_eq, hmax_mul]
  rcases le_total (ε * A) (ε * B) with hle | hge
  · have hA_fin : 0 ≤ ArchimedeanClass.mk (ε * A) := by
      have hAle : ε * A ≤ ε * x₁.1.1.1 + ε * x₂.1.1.1 := by
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ hε_pos.le
        dsimp [A]; rw [abs_le]; constructor <;> linarith [x₁.1.2, x₂.1.2]
      have h12 : 0 ≤ ArchimedeanClass.mk (ε * x₁.1.1.1 + ε * x₂.1.1.1) :=
        le_trans (le_min x₁.2 x₂.2) (min_le_mk_add _ _)
      exact h12.trans (mk_antitoneOn (mul_nonneg hε_pos.le (abs_nonneg _))
        (add_nonneg (mul_nonneg hε_pos.le x₁.1.2) (mul_nonneg hε_pos.le x₂.1.2)) hAle)
    have hB_fin : 0 ≤ ArchimedeanClass.mk (ε * B) := by
      rwa [hmax_mul, max_eq_right hle] at hmax_fin
    rw [max_eq_right hle, max_eq_right (stdPart_monotoneOn hA_fin hB_fin hle)]
  · have hA_fin : 0 ≤ ArchimedeanClass.mk (ε * A) := by
      rwa [hmax_mul, max_eq_left hge] at hmax_fin
    by_cases hB_fin : 0 ≤ ArchimedeanClass.mk (ε * B)
    · rw [max_eq_left hge, max_eq_left (stdPart_monotoneOn hB_fin hA_fin hge)]
    · push Not at hB_fin
      have hst_B : stdPart (ε * B) = 0 := stdPart_eq_zero.mpr hB_fin.ne
      have hst_A : 0 ≤ stdPart (ε * A) := stdPart_nonneg (mul_nonneg hε_pos.le (abs_nonneg _))
      rw [max_eq_left hge, hst_B, max_eq_left hst_A]

/-- Agreement with `LobachevskyGeometry.lean` equation `(2.10)` on any ultrapower
`Filter.Germ (U : Filter ι) ℝ`: the rescaled Poincaré disc distance `stdPart (ε * (2 * starDist))`
coincides identically with `hyperbolicAsympDist`. -/
theorem hyperbolicAsympDist_eq_poincareDisc_stdPart {ι : Type*} (U : Ultrafilter ι)
    {ε : Filter.Germ (U : Filter ι) ℝ} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε)
    (x₁ x₂ : HyperbolicFiniteGalaxy (Filter.Germ (U : Filter ι) ℝ) ε) :
    let p₁ : Filter.Germ (U : Filter ι) TauCeti.PoincareDisc :=
      Filter.Germ.map₂ poincarePolarPoint x₁.1.1.1 x₁.1.1.2.1
    let p₂ : Filter.Germ (U : Filter ι) TauCeti.PoincareDisc :=
      Filter.Germ.map₂ poincarePolarPoint x₂.1.1.1 x₂.1.1.2.1
    stdPart (ε * (2 * starDist U p₁ p₂)) = hyperbolicAsympDist _ ε x₁.1 x₂.1 := by
  intro p₁ p₂
  have hdiff_bound :
      |ε * (2 * starDist U p₁ p₂) -
        ε * NonstandardRealExt.starLog (hyperbolicStarDistArg _ x₁.1 x₂.1)| ≤
      ε * (Real.log 8 : Filter.Germ (U : Filter ι) ℝ) := by
    have hmul : ε * (2 * starDist U p₁ p₂) -
        ε * NonstandardRealExt.starLog (hyperbolicStarDistArg _ x₁.1 x₂.1) =
        ε * (2 * starDist U p₁ p₂ -
          NonstandardRealExt.starLog (hyperbolicStarDistArg _ x₁.1 x₂.1)) := by ring
    rw [hmul, abs_mul, abs_of_pos hε_pos]
    refine mul_le_mul_of_nonneg_left ?_ hε_pos.le
    rw [starDist_def, hyperbolicStarDistArg_def, circleLift_def, circleLift_def]
    dsimp [p₁, p₂, NonstandardRealExt.starLog,
      NonstandardRealExt.starExp, NonstandardRealExt.starCos]
    have hρ₁ := x₁.1.2
    have hρ₂ := x₂.1.2
    revert hρ₁ hρ₂
    refine Filter.Germ.inductionOn x₁.1.1.1 fun fr₁ ↦
      Filter.Germ.inductionOn x₂.1.1.1 fun fr₂ ↦
        Filter.Germ.inductionOn x₁.1.1.2.1 fun fφ₁ ↦
          Filter.Germ.inductionOn x₂.1.1.2.1 fun fφ₂ hfr₁ hfr₂ ↦ ?_
    have hr₁_ev : ∀ᶠ i in (U : Filter ι), 0 ≤ fr₁ i := Filter.Germ.coe_le.mp hfr₁
    have hr₂_ev : ∀ᶠ i in (U : Filter ι), 0 ≤ fr₂ i := Filter.Germ.coe_le.mp hfr₂
    exact Filter.Germ.coe_le.mpr ((hr₁_ev.and hr₂_ev).mono fun i ⟨hr₁, hr₂⟩ ↦
      abs_two_mul_dist_poincarePolarPoint_sub_log_le hr₁ hr₂ (fφ₁ i) (fφ₂ i))
  have hfin_log := finite_hyperbolicLogArg _ hε_pos hε_inf x₁ x₂
  have hfin_err : 0 ≤ ArchimedeanClass.mk (ε * (Real.log 8 : Filter.Germ (U : Filter ι) ℝ)) := by
    rw [mk_mul]
    exact add_nonneg hε_inf.le (NonstandardRealExt.archimedeanClassMk_toReal_nonneg (Real.log 8))
  have herr_zero : stdPart (ε * (Real.log 8 : Filter.Germ (U : Filter ι) ℝ)) = 0 := by
    apply stdPart_eq_zero.mpr
    rw [mk_mul]
    exact (add_pos_of_pos_of_nonneg hε_inf
      (NonstandardRealExt.archimedeanClassMk_toReal_nonneg (Real.log 8))).ne'
  have hsub_fin : 0 ≤ ArchimedeanClass.mk
      (ε * (2 * starDist U p₁ p₂) -
        ε * NonstandardRealExt.starLog (hyperbolicStarDistArg _ x₁.1 x₂.1)) := by
    rw [← mk_abs]
    exact hfin_err.trans (mk_antitoneOn (abs_nonneg _)
      (mul_nonneg hε_pos.le (Filter.Germ.coe_le.mpr (Eventually.of_forall fun _ ↦
        Real.log_nonneg (by norm_num)))) hdiff_bound)
  have hsub_inf : stdPart (ε * (2 * starDist U p₁ p₂) -
      ε * NonstandardRealExt.starLog (hyperbolicStarDistArg _ x₁.1 x₂.1)) = 0 := by
    apply stdPart_eq_zero.mpr
    rw [← mk_abs]
    refine (lt_of_lt_of_le ?_ (mk_antitoneOn (abs_nonneg _)
      (mul_nonneg hε_pos.le (Filter.Germ.coe_le.mpr (Eventually.of_forall fun _ ↦
        Real.log_nonneg (by norm_num)))) hdiff_bound)).ne'
    rw [mk_mul]
    exact add_pos_of_pos_of_nonneg hε_inf
      (NonstandardRealExt.archimedeanClassMk_toReal_nonneg (Real.log 8))
  have hfin_d : 0 ≤ ArchimedeanClass.mk (ε * (2 * starDist U p₁ p₂)) := by
    have hsum : ε * (2 * starDist U p₁ p₂) =
        (ε * (2 * starDist U p₁ p₂) -
          ε * NonstandardRealExt.starLog (hyperbolicStarDistArg _ x₁.1 x₂.1)) +
        ε * NonstandardRealExt.starLog (hyperbolicStarDistArg _ x₁.1 x₂.1) := by ring
    rw [hsum]
    exact le_trans (le_min hsub_fin hfin_log) (min_le_mk_add _ _)
  have heq := stdPart_sub hfin_d hfin_log
  rw [hsub_inf] at heq
  exact sub_eq_zero.mp heq.symm

end HyperbolicGeometryNonstandard

/-! ### Height Function `g(λ)` and Tree Space `F_M` (`main.tex:491–507, 571`) -/

section HeightAndTreeSpace

universe u

variable (K : Type u) [LinearOrder K] [Field K] [IsOrderedRing K] [NonstandardRealExt K]

/-- Height function $g(\lambda) = \mathrm{st}(-\varepsilon \log |a_\lambda|)$ from equation
`(4.4)` (`main.tex:494`). -/
noncomputable def heightOfClass (ε : K) (l : ArchClassGroup K) : ℝ :=
  stdPart (-ε * NonstandardRealExt.starLog |archRep K l|)

/-- Definitional unfolding of `heightOfClass`. -/
theorem heightOfClass_def (ε : K) (l : ArchClassGroup K) :
    heightOfClass K ε l = stdPart (-ε * NonstandardRealExt.starLog |archRep K l|) := rfl

@[simp]
theorem heightOfClass_one (ε : K) : heightOfClass K ε (archClassOne K) = 0 := by
  simp [heightOfClass, archRep_one, NonstandardRealExt.starLog_one]

theorem heightOfClass_nonneg {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε)
    {l : ArchClassGroup K} (hl_bot : ⊥ < l) (hl_one : l ≤ archClassOne K) :
    0 ≤ heightOfClass K ε l := by
  have hrep0 : archRep K l ≠ 0 := archRep_ne_zero_of_ne_bot hl_bot.ne'
  have hle_one : ArchimedeanClass.mk (1 : K) ≤ ArchimedeanClass.mk (archRep K l) := by
    change OrderDual.ofDual (archClassOne K) ≤ OrderDual.ofDual (archClassOf (archRep K l))
    rw [archClassOf_archRep_of_ne_bot hl_bot.ne']
    exact OrderDual.ofDual_le_ofDual.mpr hl_one
  obtain ⟨n, hn⟩ := ArchimedeanClass.mk_le_mk.mp hle_one
  rw [abs_one, _root_.nsmul_eq_mul] at hn
  have hn_pos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · simp only [Nat.cast_zero, zero_mul, abs_nonpos_iff] at hn
      exact absurd hn hrep0
    · exact hp
  have hlog_le : NonstandardRealExt.starLog |archRep K l| ≤
      NonstandardRealExt.toReal (Real.log n) := by
    rw [← NonstandardRealExt.starLog_toReal]
    refine NonstandardRealExt.starLog_le_starLog (abs_pos.mpr hrep0) ?_
    have hnat_eq : (n : K) = NonstandardRealExt.toReal (n : ℝ) := by simp
    rw [hnat_eq, mul_one] at hn
    exact hn
  have hmul_ge : -ε * NonstandardRealExt.toReal (Real.log n) ≤
      -ε * NonstandardRealExt.starLog |archRep K l| :=
    mul_le_mul_of_nonpos_left hlog_le (neg_nonpos.mpr hε_pos.le)
  have hlb_fin : 0 ≤ ArchimedeanClass.mk (-ε * NonstandardRealExt.toReal (Real.log n)) := by
    rw [mk_mul, mk_neg]
    exact add_nonneg hε_inf.le (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _)
  have hlb_zero : stdPart (-ε * NonstandardRealExt.toReal (Real.log n)) = 0 := by
    apply stdPart_eq_zero.mpr
    rw [mk_mul, mk_neg]
    exact (add_pos_of_pos_of_nonneg hε_inf
      (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _)).ne'
  by_cases hfin : 0 ≤ ArchimedeanClass.mk (-ε * NonstandardRealExt.starLog |archRep K l|)
  · rw [← hlb_zero]
    exact stdPart_monotoneOn hlb_fin hfin hmul_ge
  · push Not at hfin
    exact (stdPart_eq_zero.mpr hfin.ne).ge

theorem heightOfClass_antitone {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε)
    {l₁ l₂ : ArchClassGroup K} (hl₁ : ⊥ < l₁) (hle : l₁ ≤ l₂) (hl₂_one : l₂ ≤ archClassOne K)
    (hfin₁ : 0 ≤ ArchimedeanClass.mk (-ε * NonstandardRealExt.starLog |archRep K l₁|)) :
    heightOfClass K ε l₂ ≤ heightOfClass K ε l₁ := by
  have hl₂ : ⊥ < l₂ := hl₁.trans_le hle
  have hrep₁ : archRep K l₁ ≠ 0 := archRep_ne_zero_of_ne_bot hl₁.ne'
  have hrep₂ : archRep K l₂ ≠ 0 := archRep_ne_zero_of_ne_bot hl₂.ne'
  have hmk_le : ArchimedeanClass.mk (archRep K l₂) ≤ ArchimedeanClass.mk (archRep K l₁) := by
    change OrderDual.ofDual (archClassOf (archRep K l₂)) ≤
      OrderDual.ofDual (archClassOf (archRep K l₁))
    rw [archClassOf_archRep_of_ne_bot hl₁.ne', archClassOf_archRep_of_ne_bot hl₂.ne']
    exact OrderDual.ofDual_le_ofDual.mpr hle
  obtain ⟨n, hn⟩ := ArchimedeanClass.mk_le_mk.mp hmk_le
  rw [_root_.nsmul_eq_mul] at hn
  have hn_pos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · simp only [Nat.cast_zero, zero_mul, abs_nonpos_iff] at hn
      exact absurd hn hrep₁
    · exact hp
  have hnat_eq : (n : K) = NonstandardRealExt.toReal (n : ℝ) := by simp
  rw [hnat_eq] at hn
  have hlog_le : NonstandardRealExt.starLog |archRep K l₁| ≤
      NonstandardRealExt.toReal (Real.log n) + NonstandardRealExt.starLog |archRep K l₂| := by
    calc
      NonstandardRealExt.starLog |archRep K l₁|
        ≤ NonstandardRealExt.starLog (NonstandardRealExt.toReal (n : ℝ) * |archRep K l₂|) :=
          NonstandardRealExt.starLog_le_starLog (abs_pos.mpr hrep₁) hn
      _ = NonstandardRealExt.starLog (NonstandardRealExt.toReal (n : ℝ)) +
            NonstandardRealExt.starLog |archRep K l₂| :=
          NonstandardRealExt.starLog_mul (by
            rw [← map_zero NonstandardRealExt.toReal]
            exact NonstandardRealExt.toReal.monotone'.strictMono_of_injective
              NonstandardRealExt.toReal.injective (Nat.cast_pos.mpr hn_pos))
            (abs_pos.mpr hrep₂)
      _ = NonstandardRealExt.toReal (Real.log n) + NonstandardRealExt.starLog |archRep K l₂| := by
          rw [NonstandardRealExt.starLog_toReal]
  have hmul_le : -ε * NonstandardRealExt.starLog |archRep K l₂| ≤
      -ε * NonstandardRealExt.starLog |archRep K l₁| +
        ε * NonstandardRealExt.toReal (Real.log n) := by
    have h1 := mul_le_mul_of_nonpos_left hlog_le (neg_nonpos.mpr hε_pos.le)
    linarith
  have herr_fin : 0 ≤ ArchimedeanClass.mk (ε * NonstandardRealExt.toReal (Real.log n)) := by
    rw [mk_mul]
    exact add_nonneg hε_inf.le (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _)
  have herr_zero : stdPart (ε * NonstandardRealExt.toReal (Real.log n)) = 0 := by
    apply stdPart_eq_zero.mpr
    rw [mk_mul]
    exact (add_pos_of_pos_of_nonneg hε_inf
      (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _)).ne'
  have hub_fin : 0 ≤ ArchimedeanClass.mk
      (-ε * NonstandardRealExt.starLog |archRep K l₁| +
        ε * NonstandardRealExt.toReal (Real.log n)) :=
    le_trans (le_min hfin₁ herr_fin) (min_le_mk_add _ _)
  by_cases hfin₂ : 0 ≤ ArchimedeanClass.mk (-ε * NonstandardRealExt.starLog |archRep K l₂|)
  · have hst := stdPart_monotoneOn hfin₂ hub_fin hmul_le
    rw [stdPart_add hfin₁ herr_fin, herr_zero, add_zero] at hst
    exact hst
  · push Not at hfin₂
    rw [heightOfClass, stdPart_eq_zero.mpr hfin₂.ne]
    exact heightOfClass_nonneg K hε_pos hε_inf hl₁ (hle.trans hl₂_one)

/-- Equation `(4.9)–(4.10)` (`main.tex:529–535`): for any nonzero $u \in K$ with finite
$\varepsilon \log |u|$, $g(\lambda(u)) = \mathrm{st}(-\varepsilon \log |u|)$. -/
theorem heightOfClass_archClassOf_eq {ε : K} (hε_inf : 0 < ArchimedeanClass.mk ε)
    {u : K} (hu : u ≠ 0) (hfin : 0 ≤ ArchimedeanClass.mk (-ε * NonstandardRealExt.starLog |u|)) :
    0 ≤ ArchimedeanClass.mk (-ε * NonstandardRealExt.starLog |archRep K (archClassOf u)|) ∧
      heightOfClass K ε (archClassOf u) = stdPart (-ε * NonstandardRealExt.starLog |u|) := by
  have hl : archClassOf u ≠ ⊥ := mt archClassOf_eq_bot_iff.mp hu
  have hrep0 : archRep K (archClassOf u) ≠ 0 := archRep_ne_zero_of_ne_bot hl
  have hmk_eq : ArchimedeanClass.mk |archRep K (archClassOf u)| = ArchimedeanClass.mk |u| := by
    rw [mk_abs, mk_abs]
    exact congrArg OrderDual.ofDual (archClassOf_archRep_of_ne_bot hl)
  have hdiff_fin : 0 ≤ ArchimedeanClass.mk
      (NonstandardRealExt.starLog |archRep K (archClassOf u)| -
        NonstandardRealExt.starLog |u|) :=
    NonstandardRealExt.archimedeanClassMk_starLog_sub_nonneg
      (abs_pos.mpr hrep0) (abs_pos.mpr hu) hmk_eq
  have heps_diff_fin : 0 ≤ ArchimedeanClass.mk
      (-ε * NonstandardRealExt.starLog |archRep K (archClassOf u)| -
        (-ε * NonstandardRealExt.starLog |u|)) := by
    have hfac : -ε * NonstandardRealExt.starLog |archRep K (archClassOf u)| -
        (-ε * NonstandardRealExt.starLog |u|) =
        (-ε) * (NonstandardRealExt.starLog |archRep K (archClassOf u)| -
          NonstandardRealExt.starLog |u|) := by ring
    rw [hfac, mk_mul, mk_neg]
    exact add_nonneg hε_inf.le hdiff_fin
  have heps_diff_zero : stdPart
      (-ε * NonstandardRealExt.starLog |archRep K (archClassOf u)| -
        (-ε * NonstandardRealExt.starLog |u|)) = 0 := by
    apply stdPart_eq_zero.mpr
    have hfac : -ε * NonstandardRealExt.starLog |archRep K (archClassOf u)| -
        (-ε * NonstandardRealExt.starLog |u|) =
        (-ε) * (NonstandardRealExt.starLog |archRep K (archClassOf u)| -
          NonstandardRealExt.starLog |u|) := by ring
    rw [hfac, mk_mul, mk_neg]
    exact (add_pos_of_pos_of_nonneg hε_inf hdiff_fin).ne'
  have hrep_fin : 0 ≤ ArchimedeanClass.mk
      (-ε * NonstandardRealExt.starLog |archRep K (archClassOf u)|) := by
    have hsum : -ε * NonstandardRealExt.starLog |archRep K (archClassOf u)| =
        (-ε * NonstandardRealExt.starLog |archRep K (archClassOf u)| -
          (-ε * NonstandardRealExt.starLog |u|)) +
        (-ε * NonstandardRealExt.starLog |u|) := by ring
    rw [hsum]
    exact le_trans (le_min heps_diff_fin hfin) (min_le_mk_add _ _)
  refine ⟨hrep_fin, ?_⟩
  have hsub := stdPart_sub hrep_fin hfin
  rw [heps_diff_zero] at hsub
  exact sub_eq_zero.mp hsub.symm

/-- Equation `(4.12)` (`main.tex:549`): for $\rho \ge 0$ with $\varepsilon \rho$ finite,
$\lambda = \lambda(e^{-\rho})$ satisfies $\bot < \lambda \le \lambda_0$, finite height, and
$g(\lambda(e^{-\rho})) = \mathrm{st}(\varepsilon \rho)$. -/
theorem heightOfClass_archClassOf_starExp_neg {ε : K}
    (hε_inf : 0 < ArchimedeanClass.mk ε) {ρ : K} (hρ : 0 ≤ ρ)
    (hρ_fin : 0 ≤ ArchimedeanClass.mk (ε * ρ)) :
    let l := archClassOf (NonstandardRealExt.starExp (-ρ))
    ⊥ < l ∧ l ≤ archClassOne K ∧
      0 ≤ ArchimedeanClass.mk (-ε * NonstandardRealExt.starLog |archRep K l|) ∧
      heightOfClass K ε l = stdPart (ε * ρ) := by
  intro l
  have hexp_pos : 0 < NonstandardRealExt.starExp (-ρ) := NonstandardRealExt.starExp_pos _
  have hl_bot : ⊥ < l :=
    bot_lt_iff_ne_bot.mpr (mt archClassOf_eq_bot_iff.mp hexp_pos.ne')
  have hl_one : l ≤ archClassOne K := by
    change OrderDual.toDual (ArchimedeanClass.mk (NonstandardRealExt.starExp (-ρ))) ≤
      OrderDual.toDual (0 : ArchimedeanClass K)
    rw [OrderDual.toDual_le_toDual, ← ArchimedeanClass.mk_one (R := K)]
    refine ArchimedeanClass.mk_le_mk.mpr ⟨1, ?_⟩
    rw [_root_.nsmul_eq_mul, Nat.cast_one, one_mul, abs_one, abs_of_pos hexp_pos,
      ← NonstandardRealExt.starExp_zero]
    exact NonstandardRealExt.starExp_strictMono.monotone (neg_nonpos.mpr hρ)
  have hlog_eq : -ε * NonstandardRealExt.starLog |NonstandardRealExt.starExp (-ρ)| = ε * ρ := by
    rw [abs_of_pos hexp_pos, NonstandardRealExt.starLog_starExp]
    ring
  have hfin_u : 0 ≤ ArchimedeanClass.mk
      (-ε * NonstandardRealExt.starLog |NonstandardRealExt.starExp (-ρ)|) := by
    rw [hlog_eq]; exact hρ_fin
  obtain ⟨hrep_fin, hht⟩ := heightOfClass_archClassOf_eq K hε_inf hexp_pos.ne' hfin_u
  rw [hlog_eq] at hht
  exact ⟨hl_bot, hl_one, hrep_fin, hht⟩

/-- Elements of Shnirelman's function space $\mathcal{F}_M$ (`main.tex:497, 571`): a lower
endpoint $\lambda_1 \in (\bot, \lambda_0]$ of finite height $g(\lambda_1)$, a leading angle
$c_0 \in S^1$, and a coefficient function $f : \Lambda \to \mathbb{R}$ supported on a
reverse well-ordered subset of $[\lambda_1, \lambda_0)$ of cardinality $< |{}^*\mathbb{R}|$. -/
structure AsymptoticFunctionData (ε : K) where
  /-- Lower endpoint $\lambda_1 \in \Lambda$ with $\bot < \lambda_1 \le \lambda_0$. -/
  lowerClass : ArchClassGroup K
  bot_lt_lowerClass : ⊥ < lowerClass
  lowerClass_le_one : lowerClass ≤ archClassOne K
  /-- Finiteness of height $g(\lambda_1) = \mathrm{st}(-\varepsilon \log |a_{\lambda_1}|)$. -/
  finite_height :
    0 ≤ ArchimedeanClass.mk (-ε * NonstandardRealExt.starLog |archRep K lowerClass|)
  /-- Leading standard-circle value $f(\lambda_0) \in S^1$. -/
  leadingAngle : AddCircle (2 * Real.pi)
  /-- Real-valued spectral function $f(\lambda)$ for $\lambda < \lambda_0$. -/
  coeff : ArchClassGroup K → ℝ
  /-- Vanishing below $\lambda_1$. -/
  coeff_eq_zero_of_lt : ∀ l < lowerClass, coeff l = 0
  /-- Vanishing at or above $\lambda_0$ (`main.tex:463`). -/
  coeff_eq_zero_of_ge : ∀ l, archClassOne K ≤ l → coeff l = 0
  /-- Well-ordered support with respect to the reverse order on $\Lambda$ (`main.tex:571`). -/
  support_wellFounded :
    WellFounded (fun a b : {l : ArchClassGroup K // coeff l ≠ 0} ↦ b.1 < a.1)
  /-- Cardinality bound $|\Sigma_f| < |{}^*\mathbb{R}|$ (`main.tex:571`). -/
  card_support_lt : #{l : ArchClassGroup K // coeff l ≠ 0} < #K

/-- Branch height $\tilde{g} = \sup\{h \in [0, \min(g(\lambda_1), g(\lambda_2))] \mid f_1(\lambda) =
f_2(\lambda) \text{ for all } \lambda \le \lambda_0 \text{ of finite height with } g(\lambda) < h\}$
from equation `(4.6)` (`main.tex:506`). -/
noncomputable def treeBranchHeight (ε : K) (f₁ f₂ : AsymptoticFunctionData K ε) : ℝ :=
  if f₁.leadingAngle ≠ f₂.leadingAngle then 0
  else sSup {h : ℝ |
    0 ≤ h ∧ h ≤ min (heightOfClass K ε f₁.lowerClass) (heightOfClass K ε f₂.lowerClass) ∧
    ∀ l ≤ archClassOne K,
      0 ≤ ArchimedeanClass.mk (-ε * NonstandardRealExt.starLog |archRep K l|) →
      heightOfClass K ε l < h → f₁.coeff l = f₂.coeff l}

/-- Definitional unfolding of `treeBranchHeight`. -/
theorem treeBranchHeight_def (ε : K) (f₁ f₂ : AsymptoticFunctionData K ε) :
    treeBranchHeight K ε f₁ f₂ =
      if f₁.leadingAngle ≠ f₂.leadingAngle then 0
      else sSup {h : ℝ |
        0 ≤ h ∧ h ≤ min (heightOfClass K ε f₁.lowerClass) (heightOfClass K ε f₂.lowerClass) ∧
        ∀ l ≤ archClassOne K,
          0 ≤ ArchimedeanClass.mk (-ε * NonstandardRealExt.starLog |archRep K l|) →
          heightOfClass K ε l < h → f₁.coeff l = f₂.coeff l} := rfl

/-- Tree pseudometric $\delta((f_1, \lambda_1), (f_2, \lambda_2)) = (g(\lambda_1) - \tilde{g}) +
(g(\lambda_2) - \tilde{g})$ from equation `(4.5)` (`main.tex:500`). -/
noncomputable def treePseudoDist (ε : K) (f₁ f₂ : AsymptoticFunctionData K ε) : ℝ :=
  (heightOfClass K ε f₁.lowerClass - treeBranchHeight K ε f₁ f₂) +
  (heightOfClass K ε f₂.lowerClass - treeBranchHeight K ε f₁ f₂)

/-- Definitional unfolding of `treePseudoDist`. -/
theorem treePseudoDist_def (ε : K) (f₁ f₂ : AsymptoticFunctionData K ε) :
    treePseudoDist K ε f₁ f₂ =
      (heightOfClass K ε f₁.lowerClass - treeBranchHeight K ε f₁ f₂) +
      (heightOfClass K ε f₂.lowerClass - treeBranchHeight K ε f₁ f₂) := rfl

theorem treeBranchHeight_nonneg {ε : K} (f₁ f₂ : AsymptoticFunctionData K ε) :
    0 ≤ treeBranchHeight K ε f₁ f₂ := by
  by_cases hne : f₁.leadingAngle ≠ f₂.leadingAngle
  · rw [treeBranchHeight, ite_eq_left hne]
  · rw [treeBranchHeight, ite_eq_right hne]
    refine Real.sSup_nonneg ?_
    rintro h ⟨hh0, _⟩
    exact hh0

theorem treeBranchHeight_le_min {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε)
    (f₁ f₂ : AsymptoticFunctionData K ε) :
    treeBranchHeight K ε f₁ f₂ ≤
      min (heightOfClass K ε f₁.lowerClass) (heightOfClass K ε f₂.lowerClass) := by
  have hg₁ := heightOfClass_nonneg K hε_pos hε_inf f₁.bot_lt_lowerClass f₁.lowerClass_le_one
  have hg₂ := heightOfClass_nonneg K hε_pos hε_inf f₂.bot_lt_lowerClass f₂.lowerClass_le_one
  by_cases hne : f₁.leadingAngle ≠ f₂.leadingAngle
  · rw [treeBranchHeight, ite_eq_left hne]
    exact le_min hg₁ hg₂
  · rw [treeBranchHeight, ite_eq_right hne]
    refine csSup_le ?_ ?_
    · refine ⟨0, le_rfl, le_min hg₁ hg₂, fun l hl _ hlt ↦ ?_⟩
      rcases eq_bot_or_bot_lt l with rfl | hl_bot
      · rw [f₁.coeff_eq_zero_of_lt ⊥ f₁.bot_lt_lowerClass,
          f₂.coeff_eq_zero_of_lt ⊥ f₂.bot_lt_lowerClass]
      · exact absurd hlt (not_lt_of_ge (heightOfClass_nonneg K hε_pos hε_inf hl_bot hl))
    · rintro h ⟨_, hh_le, _⟩
      exact hh_le

theorem treeBranchHeight_self {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε)
    (f : AsymptoticFunctionData K ε) :
    treeBranchHeight K ε f f = heightOfClass K ε f.lowerClass := by
  have hg := heightOfClass_nonneg K hε_pos hε_inf f.bot_lt_lowerClass f.lowerClass_le_one
  have hle := treeBranchHeight_le_min K hε_pos hε_inf f f
  rw [min_self] at hle
  refine le_antisymm hle ?_
  rw [treeBranchHeight, ite_eq_right (not_not.mpr rfl)]
  refine le_csSup ?_ ⟨hg, le_min le_rfl le_rfl, fun _ _ _ _ ↦ rfl⟩
  refine ⟨heightOfClass K ε f.lowerClass, ?_⟩
  rintro h ⟨_, hh_le, _⟩
  exact hh_le.trans (min_le_left _ _)

theorem treeBranchHeight_comm {ε : K} (f₁ f₂ : AsymptoticFunctionData K ε) :
    treeBranchHeight K ε f₁ f₂ = treeBranchHeight K ε f₂ f₁ := by
  dsimp [treeBranchHeight]
  by_cases hne : f₁.leadingAngle ≠ f₂.leadingAngle
  · rw [ite_eq_left hne, ite_eq_left (Ne.symm hne)]
  · rw [ite_eq_right hne, ite_eq_right (not_not_intro (not_not.mp hne).symm)]
    congr 1
    ext h
    simp only [Set.mem_ofPred_eq, min_comm]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun l hl hfin hlt ↦ (h3 l hl hfin hlt).symm⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun l hl hfin hlt ↦ (h3 l hl hfin hlt).symm⟩

theorem min_treeBranchHeight_le {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε)
    (f₁ f₂ f₃ : AsymptoticFunctionData K ε) :
    min (treeBranchHeight K ε f₁ f₂) (treeBranchHeight K ε f₂ f₃) ≤
      treeBranchHeight K ε f₁ f₃ := by
  set h₁₂ := treeBranchHeight K ε f₁ f₂
  set h₂₃ := treeBranchHeight K ε f₂ f₃
  rcases le_or_gt (min h₁₂ h₂₃) 0 with hle0 | hpos
  · exact hle0.trans (treeBranchHeight_nonneg K f₁ f₃)
  · have h₁₂_pos : 0 < h₁₂ := lt_of_lt_of_le hpos (min_le_left _ _)
    have h₂₃_pos : 0 < h₂₃ := lt_of_lt_of_le hpos (min_le_right _ _)
    have hang₁₂ : f₁.leadingAngle = f₂.leadingAngle := by
      by_contra hne
      have : h₁₂ = 0 := by dsimp [h₁₂, treeBranchHeight]; rw [ite_eq_left hne]
      linarith
    have hang₂₃ : f₂.leadingAngle = f₃.leadingAngle := by
      by_contra hne
      have : h₂₃ = 0 := by dsimp [h₂₃, treeBranchHeight]; rw [ite_eq_left hne]
      linarith
    have hang₁₃ : f₁.leadingAngle = f₃.leadingAngle := hang₁₂.trans hang₂₃
    have hle₁₂ := treeBranchHeight_le_min K hε_pos hε_inf f₁ f₂
    have hle₂₃ := treeBranchHeight_le_min K hε_pos hε_inf f₂ f₃
    have hmin_le : min h₁₂ h₂₃ ≤
        min (heightOfClass K ε f₁.lowerClass) (heightOfClass K ε f₃.lowerClass) :=
      le_min
        ((min_le_left _ _).trans (hle₁₂.trans (min_le_left _ _)))
        ((min_le_right _ _).trans (hle₂₃.trans (min_le_right _ _)))
    have hcoeff_eq : ∀ l ≤ archClassOne K,
        0 ≤ ArchimedeanClass.mk (-ε * NonstandardRealExt.starLog |archRep K l|) →
        heightOfClass K ε l < min h₁₂ h₂₃ → f₁.coeff l = f₃.coeff l := by
      intro l hl hfin hlt
      have hlt₁₂ : heightOfClass K ε l < h₁₂ := lt_of_lt_of_le hlt (min_le_left _ _)
      have hlt₂₃ : heightOfClass K ε l < h₂₃ := lt_of_lt_of_le hlt (min_le_right _ _)
      have h12_mem : ∃ x ∈ {h : ℝ |
          0 ≤ h ∧ h ≤ min (heightOfClass K ε f₁.lowerClass) (heightOfClass K ε f₂.lowerClass) ∧
          ∀ l ≤ archClassOne K,
            0 ≤ ArchimedeanClass.mk (-ε * NonstandardRealExt.starLog |archRep K l|) →
            heightOfClass K ε l < h → f₁.coeff l = f₂.coeff l},
          heightOfClass K ε l < x := by
        by_contra hnot
        push Not at hnot
        have : h₁₂ ≤ heightOfClass K ε l := by
          dsimp [h₁₂, treeBranchHeight]
          rw [ite_eq_right (not_not.mpr hang₁₂)]
          refine csSup_le ?_ hnot
          refine ⟨0, le_rfl, le_min
            (heightOfClass_nonneg K hε_pos hε_inf f₁.bot_lt_lowerClass f₁.lowerClass_le_one)
            (heightOfClass_nonneg K hε_pos hε_inf f₂.bot_lt_lowerClass f₂.lowerClass_le_one),
            fun l' hl' _ hlt' ↦ ?_⟩
          rcases eq_bot_or_bot_lt l' with rfl | hl'_bot
          · rw [f₁.coeff_eq_zero_of_lt ⊥ f₁.bot_lt_lowerClass,
              f₂.coeff_eq_zero_of_lt ⊥ f₂.bot_lt_lowerClass]
          · exact absurd hlt' (not_lt_of_ge (heightOfClass_nonneg K hε_pos hε_inf hl'_bot hl'))
        linarith
      have h23_mem : ∃ x ∈ {h : ℝ |
          0 ≤ h ∧ h ≤ min (heightOfClass K ε f₂.lowerClass) (heightOfClass K ε f₃.lowerClass) ∧
          ∀ l ≤ archClassOne K,
            0 ≤ ArchimedeanClass.mk (-ε * NonstandardRealExt.starLog |archRep K l|) →
            heightOfClass K ε l < h → f₂.coeff l = f₃.coeff l},
          heightOfClass K ε l < x := by
        by_contra hnot
        push Not at hnot
        have : h₂₃ ≤ heightOfClass K ε l := by
          dsimp [h₂₃, treeBranchHeight]
          rw [ite_eq_right (not_not.mpr hang₂₃)]
          refine csSup_le ?_ hnot
          refine ⟨0, le_rfl, le_min
            (heightOfClass_nonneg K hε_pos hε_inf f₂.bot_lt_lowerClass f₂.lowerClass_le_one)
            (heightOfClass_nonneg K hε_pos hε_inf f₃.bot_lt_lowerClass f₃.lowerClass_le_one),
            fun l' hl' _ hlt' ↦ ?_⟩
          rcases eq_bot_or_bot_lt l' with rfl | hl'_bot
          · rw [f₂.coeff_eq_zero_of_lt ⊥ f₂.bot_lt_lowerClass,
              f₃.coeff_eq_zero_of_lt ⊥ f₃.bot_lt_lowerClass]
          · exact absurd hlt' (not_lt_of_ge (heightOfClass_nonneg K hε_pos hε_inf hl'_bot hl'))
        linarith
      obtain ⟨x₁, hx₁_mem, hx₁_gt⟩ := h12_mem
      obtain ⟨x₂, hx₂_mem, hx₂_gt⟩ := h23_mem
      exact (hx₁_mem.2.2 l hl hfin hx₁_gt).trans (hx₂_mem.2.2 l hl hfin hx₂_gt)
    dsimp [treeBranchHeight]
    rw [ite_eq_right (not_not.mpr hang₁₃)]
    refine le_csSup ⟨min (heightOfClass K ε f₁.lowerClass) (heightOfClass K ε f₃.lowerClass),
      fun _ hh ↦ hh.2.1⟩ ?_
    exact ⟨hpos.le, hmin_le, hcoeff_eq⟩

/-- Pseudometric space structure on `AsymptoticFunctionData K ε` induced by `treePseudoDist`. -/
@[instance_reducible]
noncomputable def pseudoMetricSpaceAsymptoticFunctionData {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) :
    PseudoMetricSpace (AsymptoticFunctionData K ε) where
  dist := treePseudoDist K ε
  dist_self f := by
    simp [treePseudoDist, treeBranchHeight_self K hε_pos hε_inf]
  dist_comm f₁ f₂ := by
    dsimp [treePseudoDist]
    rw [treeBranchHeight_comm, add_comm]
  dist_triangle f₁ f₂ f₃ := by
    dsimp [treePseudoDist]
    have h1 := min_treeBranchHeight_le K hε_pos hε_inf f₁ f₂ f₃
    have h2 : max (treeBranchHeight K ε f₁ f₂) (treeBranchHeight K ε f₂ f₃) ≤
        heightOfClass K ε f₂.lowerClass :=
      max_le
        ((treeBranchHeight_le_min K hε_pos hε_inf f₁ f₂).trans (min_le_right _ _))
        ((treeBranchHeight_le_min K hε_pos hε_inf f₂ f₃).trans (min_le_left _ _))
    have hsum : treeBranchHeight K ε f₁ f₂ + treeBranchHeight K ε f₂ f₃ ≤
        treeBranchHeight K ε f₁ f₃ + heightOfClass K ε f₂.lowerClass := by
      have hmm := min_add_max (treeBranchHeight K ε f₁ f₂) (treeBranchHeight K ε f₂ f₃)
      linarith
    linarith

/-- Shnirelman's tree space $\mathcal{F}_M$ (`main.tex:571`), realized as the metric separation
quotient of `AsymptoticFunctionData K ε`. -/
abbrev AsymptoticTreeSpace {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε) :
    Type u :=
  @SeparationQuotient (AsymptoticFunctionData K ε)
    (pseudoMetricSpaceAsymptoticFunctionData K hε_pos hε_inf).toUniformSpace.toTopologicalSpace

/-- Canonical `MetricSpace` instance on `AsymptoticTreeSpace K hε_pos hε_inf`. -/
noncomputable instance instMetricSpaceAsymptoticTreeSpace {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) :
    MetricSpace (AsymptoticTreeSpace K hε_pos hε_inf) :=
  @SeparationQuotient.instMetricSpace (AsymptoticFunctionData K ε)
    (pseudoMetricSpaceAsymptoticFunctionData K hε_pos hε_inf)

/-- Quotient projection into `AsymptoticTreeSpace K hε_pos hε_inf`. -/
noncomputable def AsymptoticTreeSpace.mk {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) (f : AsymptoticFunctionData K ε) :
    AsymptoticTreeSpace K hε_pos hε_inf :=
  @SeparationQuotient.mk (AsymptoticFunctionData K ε)
    (pseudoMetricSpaceAsymptoticFunctionData K hε_pos hε_inf).toUniformSpace.toTopologicalSpace f

theorem AsymptoticTreeSpace.dist_mk {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) (f₁ f₂ : AsymptoticFunctionData K ε) :
    dist (AsymptoticTreeSpace.mk K hε_pos hε_inf f₁)
      (AsymptoticTreeSpace.mk K hε_pos hε_inf f₂) =
      treePseudoDist K ε f₁ f₂ :=
  @SeparationQuotient.dist_mk (AsymptoticFunctionData K ε)
    (pseudoMetricSpaceAsymptoticFunctionData K hε_pos hε_inf) f₁ f₂

end HeightAndTreeSpace

end Papers.arxiv_2604_13089
