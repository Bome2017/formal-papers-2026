module

public import Papers.arxiv_2604_13089.MoebiusPolarTranslation

/-!
# Homogeneity of the Asymptotic Space `H_{0,M}` (Theorem 6.1)

This module formalizes Section 6.1 of Alexander Shnirelman's paper *On the Structure of
Asymptotic Space of the Lobachevsky Plane* (`arXiv:2604.13089v1`, `main.tex:703–725`):
- **Transferred hyperbolic translations (`hyperbolicTranslation`, `main.tex:715–720`)**:
  defines the translation $T_{x_0} : {}^*\mathcal{H} \to {}^*\mathcal{H}$ sending the origin
  $(0, 0)$ to $x_0 = (\rho_0, \varphi_0)$ via `moebiusPolarTranslationRel_exists_unique`.
- **Galaxy invariance and asymptotic isometries (`hyperbolicTranslation_mem_galaxy_iff`,
  `hyperbolicTranslation_dist_eq`, `hyperbolicAsympTranslation`, `main.tex:718–722`)**: shows
  that translations sending the origin to points of the finite galaxy $Y$ preserve $Y$ via the
  triangle inequality and induce self-isometries of $\mathcal{H}_{0,M}$.
- **Theorem 6.1 (`theorem_6_1_isometry_transitive`, `main.tex:712–725`)**: proves that
  $\mathcal{H}_{0,M}$ is a homogeneous metric space.

## Main declarations

- `Papers.«arxiv-2604.13089».hyperbolicTranslation`: transferred hyperbolic translation
  $T_{x_0} : {}^*\mathcal{H} \to {}^*\mathcal{H}$ (`main.tex:715–720`).
- `Papers.«arxiv-2604.13089».hyperbolicAsympTranslation`: induced self-isometry of
  $\mathcal{H}_{0, M}$ sending $[0]$ to $[x_0]$ (`main.tex:721–722`).
- `Papers.«arxiv-2604.13089».theorem_6_1_isometry_transitive`: **Theorem 6.1** (`main.tex:712`),
  transitivity of the isometry group of $\mathcal{H}_{0, M}$.

## Source correspondence

- `main.tex`, Section 6 (`The R-tree structure of the space
  \mathcal{H}_{0,M} in the case of saturated model M`, lines 703–725):
  Theorem 6.1 (`main.tex:712`).
-/

@[expose] public section

open ArchimedeanClass FirstOrder FirstOrder.Language

namespace Papers.arxiv_2604_13089

/-! ### Section 6.1: Homogeneity of $\mathcal{H}_{0, M}$ (`Theorem 6.1`, `main.tex:712–725`) -/

section Homogeneity

attribute [local instance] realNonstandardRealExt nonstandardRealStructure

universe u

variable (K : Type u) [LinearOrder K] [Field K] [IsOrderedRing K] [NonstandardRealExt K]

/-- Hyperbolic translation $T_{x_0} : {}^*\mathcal{H} \to {}^*\mathcal{H}$ sending the origin
$(0, 0)$ to $x_0 = (\rho_0, \varphi_0)$ (`main.tex:715–720`). -/
noncomputable def hyperbolicTranslation
    (helem : nonstandardRealLanguage.ElementarilyEquivalent ℝ K)
    (x₀ x : NonstandardHyperbolicPoint K) : NonstandardHyperbolicPoint K := by
  let huniq := moebiusPolarTranslationRel_exists_unique K helem
    x₀.2 x₀.1.2.2.1 x₀.1.2.2.2 x.2 x.1.2.2.1 x.1.2.2.2
  let p := Classical.choose huniq
  have hp := Classical.choose_spec huniq
  exact ⟨⟨p.1, ⟨p.2, ⟨hp.1.2.1, hp.1.2.2.1⟩⟩⟩, hp.1.1⟩

/-- The origin $(0, 0)$ in ${}^*\mathcal{H}$. -/
def hyperbolicOrigin : NonstandardHyperbolicPoint K :=
  ⟨⟨0, ⟨0, ⟨le_rfl, two_pi_toReal_pos K⟩⟩⟩, le_rfl⟩

theorem hyperbolicOrigin_mem_galaxy {ε : K} :
    0 ≤ ArchimedeanClass.mk (ε * (hyperbolicOrigin K).1.1) := by
  simp [hyperbolicOrigin]

private lemma starLog_nat_pos_infinitesimal {ε : K}
    (hε_inf : 0 < ArchimedeanClass.mk ε) (n : ℕ) :
    0 < ArchimedeanClass.mk (ε * NonstandardRealExt.starLog (n : K)) := by
  have hn_eq : (n : K) = NonstandardRealExt.toReal (n : ℝ) :=
    (map_natCast NonstandardRealExt.toReal n).symm
  rw [hn_eq, NonstandardRealExt.starLog_toReal, mk_mul]
  exact add_pos_of_pos_of_nonneg hε_inf
    (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _)

theorem hyperbolicAsympDist_eq_zero_of_rho_eq_zero
    {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε)
    {x y : NonstandardHyperbolicPoint K} (hx : x.1.1 = 0) (hy : y.1.1 = 0) :
    hyperbolicAsympDist K ε x y = 0 := by
  rw [hyperbolicAsympDist_def, stdPart_eq_zero]
  have harg_ge : 1 ≤ hyperbolicStarDistArg K x y := one_le_hyperbolicStarDistArg K x y
  have harg_le : hyperbolicStarDistArg K x y ≤ (3 : K) := by
    rw [hyperbolicStarDistArg_def, hx, hy, _root_.sub_self, abs_zero, add_zero,
      NonstandardRealExt.starExp_zero, mul_one]
    linarith [NonstandardRealExt.neg_one_le_starCos (circleLift K x.1.2 - circleLift K y.1.2)]
  have hlog_nn : 0 ≤ NonstandardRealExt.starLog (hyperbolicStarDistArg K x y) := by
    rw [← NonstandardRealExt.starLog_one]
    exact NonstandardRealExt.starLog_le_starLog zero_lt_one harg_ge
  have hlog_le : NonstandardRealExt.starLog (hyperbolicStarDistArg K x y) ≤
      NonstandardRealExt.starLog ((3 : ℕ) : K) := by
    simpa using NonstandardRealExt.starLog_le_starLog (zero_lt_one.trans_le harg_ge) harg_le
  have h3_inf := starLog_nat_pos_infinitesimal K hε_inf 3
  have hmk_le : ArchimedeanClass.mk (ε * NonstandardRealExt.starLog ((3 : ℕ) : K)) ≤
      ArchimedeanClass.mk (ε * NonstandardRealExt.starLog (hyperbolicStarDistArg K x y)) :=
    mk_antitoneOn (mul_nonneg hε_pos.le hlog_nn)
      (mul_nonneg hε_pos.le (hlog_nn.trans hlog_le))
      (mul_le_mul_of_nonneg_left hlog_le hε_pos.le)
  exact (h3_inf.trans_le hmk_le).ne'

/-- `hyperbolicTranslation` maps the origin $(0, 0)$ to $x_0$ up to zero asymptotic distance
(`main.tex:721`). -/
theorem hyperbolicTranslation_origin_dist
    (helem : nonstandardRealLanguage.ElementarilyEquivalent ℝ K)
    {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε)
    (x₀ : NonstandardHyperbolicPoint K) :
    hyperbolicAsympDist K ε (hyperbolicTranslation K helem x₀ (hyperbolicOrigin K)) x₀ = 0 := by
  let huniq := moebiusPolarTranslationRel_exists_unique K helem
    x₀.2 x₀.1.2.2.1 x₀.1.2.2.2
    (hyperbolicOrigin K).2 (hyperbolicOrigin K).1.2.2.1 (hyperbolicOrigin K).1.2.2.2
  have horig : MoebiusPolarTranslationRel K x₀.1.1 x₀.1.2.1 0 0 x₀.1.1
      (if x₀.1.1 = 0 then 0 else x₀.1.2.1) :=
    moebiusPolarTranslationRel_origin K x₀.1.1 x₀.1.2.1 x₀.2 x₀.1.2.2.1 x₀.1.2.2.2
  have hpair := ((Classical.choose_spec huniq).2
    (x₀.1.1, if x₀.1.1 = 0 then 0 else x₀.1.2.1) horig).symm
  have hfst : (hyperbolicTranslation K helem x₀ (hyperbolicOrigin K)).1.1 = x₀.1.1 :=
    congrArg (Prod.fst : K × K → K) hpair
  by_cases hρ₀0 : x₀.1.1 = 0
  · exact hyperbolicAsympDist_eq_zero_of_rho_eq_zero K hε_pos hε_inf (hfst.trans hρ₀0) hρ₀0
  · have hpt_eq : hyperbolicTranslation K helem x₀ (hyperbolicOrigin K) = x₀ := by
      apply Subtype.ext
      apply Prod.ext hfst
      apply Subtype.ext
      have hsnd := congrArg (Prod.snd : K × K → K) hpair
      rw [ite_eq_right hρ₀0] at hsnd
      exact hsnd
    rw [hpt_eq]
    exact hyperbolicAsympDist_self K ε x₀

/-- Multiplicative comparison of `hyperbolicStarDistArg` under `hyperbolicTranslation`. -/
theorem hyperbolicTranslation_starDistArg_bounds
    (helem : nonstandardRealLanguage.ElementarilyEquivalent ℝ K)
    (x₀ x₁ x₂ : NonstandardHyperbolicPoint K) :
    hyperbolicStarDistArg K x₁ x₂ ≤
      32 * hyperbolicStarDistArg K
        (hyperbolicTranslation K helem x₀ x₁) (hyperbolicTranslation K helem x₀ x₂) ∧
    hyperbolicStarDistArg K
        (hyperbolicTranslation K helem x₀ x₁) (hyperbolicTranslation K helem x₀ x₂) ≤
      32 * hyperbolicStarDistArg K x₁ x₂ := by
  let x'₁ := hyperbolicTranslation K helem x₀ x₁
  let x'₂ := hyperbolicTranslation K helem x₀ x₂
  have hrel₁ : MoebiusPolarTranslationRel K x₀.1.1 x₀.1.2.1 x₁.1.1 x₁.1.2.1 x'₁.1.1 x'₁.1.2.1 :=
    (Classical.choose_spec (moebiusPolarTranslationRel_exists_unique K helem
      x₀.2 x₀.1.2.2.1 x₀.1.2.2.2 x₁.2 x₁.1.2.2.1 x₁.1.2.2.2)).1
  have hrel₂ : MoebiusPolarTranslationRel K x₀.1.1 x₀.1.2.1 x₂.1.1 x₂.1.2.1 x'₂.1.1 x'₂.1.2.1 :=
    (Classical.choose_spec (moebiusPolarTranslationRel_exists_unique K helem
      x₀.2 x₀.1.2.2.1 x₀.1.2.2.2 x₂.2 x₂.1.2.2.1 x₂.1.2.2.2)).1
  have hres := moebiusPolarTranslationRel_dist_bounds K helem x₀.2 x₁.2 x₂.2 hrel₁ hrel₂
  dsimp only at hres
  have hcomp : ∀ a b : NonstandardHyperbolicPoint K,
      hyperbolicStarDistArg K a b ≤
        NonstandardRealExt.starExp (a.1.1 - b.1.1) + NonstandardRealExt.starExp (b.1.1 - a.1.1) +
        (1 - NonstandardRealExt.starCos (circleLift K a.1.2 - circleLift K b.1.2)) *
          NonstandardRealExt.starExp (a.1.1 + b.1.1) ∧
      NonstandardRealExt.starExp (a.1.1 - b.1.1) + NonstandardRealExt.starExp (b.1.1 - a.1.1) +
        (1 - NonstandardRealExt.starCos (circleLift K a.1.2 - circleLift K b.1.2)) *
          NonstandardRealExt.starExp (a.1.1 + b.1.1) ≤
        2 * hyperbolicStarDistArg K a b := by
    intro a b
    rw [hyperbolicStarDistArg_def]
    have hpos1 := (NonstandardRealExt.starExp_pos (a.1.1 - b.1.1)).le
    have hpos2 := (NonstandardRealExt.starExp_pos (b.1.1 - a.1.1)).le
    have habs_le1 : NonstandardRealExt.starExp (a.1.1 - b.1.1) ≤
        NonstandardRealExt.starExp |a.1.1 - b.1.1| :=
      NonstandardRealExt.starExp_strictMono.monotone (le_abs_self _)
    have habs_le2 : NonstandardRealExt.starExp (b.1.1 - a.1.1) ≤
        NonstandardRealExt.starExp |a.1.1 - b.1.1| :=
      NonstandardRealExt.starExp_strictMono.monotone (neg_sub a.1.1 b.1.1 ▸ neg_le_abs _)
    have hcos_nn : 0 ≤ (1 - NonstandardRealExt.starCos
        (circleLift K a.1.2 - circleLift K b.1.2)) *
        NonstandardRealExt.starExp (a.1.1 + b.1.1) :=
      mul_nonneg (sub_nonneg.mpr (NonstandardRealExt.starCos_le_one _))
        (NonstandardRealExt.starExp_pos _).le
    rcases le_total 0 (a.1.1 - b.1.1) with h | h
    · rw [abs_of_nonneg h] at habs_le2 ⊢
      exact ⟨by linarith, by linarith⟩
    · rw [abs_of_nonpos h, neg_sub] at habs_le1 ⊢
      exact ⟨by linarith, by linarith⟩
  have hc12 := hcomp x₁ x₂
  have hc12' := hcomp x'₁ x'₂
  have hge1 := one_le_hyperbolicStarDistArg K x₁ x₂
  have hge2 := one_le_hyperbolicStarDistArg K x'₁ x'₂
  rw [circleLift_def, circleLift_def] at hc12 hc12'
  exact ⟨by linarith [hc12.1, hc12'.2, hres.1], by linarith [hc12'.1, hc12.2, hres.2]⟩

/-- Invariance of `hyperbolicAsympDist` under `hyperbolicTranslation` on `HyperbolicFiniteGalaxy`
(`main.tex:718–722`). -/
theorem hyperbolicTranslation_dist_eq
    (helem : nonstandardRealLanguage.ElementarilyEquivalent ℝ K)
    {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε)
    (x₀ : NonstandardHyperbolicPoint K) (x₁ x₂ : HyperbolicFiniteGalaxy K ε) :
    hyperbolicAsympDist K ε
        (hyperbolicTranslation K helem x₀ x₁.1) (hyperbolicTranslation K helem x₀ x₂.1) =
      hyperbolicAsympDist K ε x₁.1 x₂.1 := by
  let E := hyperbolicStarDistArg K x₁.1 x₂.1
  let E' := hyperbolicStarDistArg K
    (hyperbolicTranslation K helem x₀ x₁.1) (hyperbolicTranslation K helem x₀ x₂.1)
  have hE_ge : 1 ≤ E := one_le_hyperbolicStarDistArg K x₁.1 x₂.1
  have hE'_ge : 1 ≤ E' := one_le_hyperbolicStarDistArg K _ _
  have hb := hyperbolicTranslation_starDistArg_bounds K helem x₀ x₁.1 x₂.1
  have hlog1 : NonstandardRealExt.starLog E ≤
      NonstandardRealExt.starLog ((32 : ℕ) : K) + NonstandardRealExt.starLog E' := by
    calc
      NonstandardRealExt.starLog E ≤ NonstandardRealExt.starLog (((32 : ℕ) : K) * E') := by
        simpa using NonstandardRealExt.starLog_le_starLog (zero_lt_one.trans_le hE_ge) hb.1
      _ = NonstandardRealExt.starLog ((32 : ℕ) : K) + NonstandardRealExt.starLog E' :=
        NonstandardRealExt.starLog_mul (by norm_num) (zero_lt_one.trans_le hE'_ge)
  have hlog2 : NonstandardRealExt.starLog E' ≤
      NonstandardRealExt.starLog ((32 : ℕ) : K) + NonstandardRealExt.starLog E := by
    calc
      NonstandardRealExt.starLog E' ≤ NonstandardRealExt.starLog (((32 : ℕ) : K) * E) := by
        simpa using NonstandardRealExt.starLog_le_starLog (zero_lt_one.trans_le hE'_ge) hb.2
      _ = NonstandardRealExt.starLog ((32 : ℕ) : K) + NonstandardRealExt.starLog E :=
        NonstandardRealExt.starLog_mul (by norm_num) (zero_lt_one.trans_le hE_ge)
  have h32_inf : 0 < ArchimedeanClass.mk (ε * NonstandardRealExt.starLog ((32 : ℕ) : K)) :=
    starLog_nat_pos_infinitesimal K hε_inf 32
  have h32_std : stdPart (ε * NonstandardRealExt.starLog ((32 : ℕ) : K)) = 0 :=
    stdPart_eq_zero.mpr h32_inf.ne'
  have hfinE : 0 ≤ ArchimedeanClass.mk (ε * NonstandardRealExt.starLog E) :=
    finite_hyperbolicLogArg K hε_pos hε_inf x₁ x₂
  have hfinE' : 0 ≤ ArchimedeanClass.mk (ε * NonstandardRealExt.starLog E') := by
    have hlog32_nn : 0 ≤ NonstandardRealExt.starLog ((32 : ℕ) : K) := by
      rw [← NonstandardRealExt.starLog_one]
      exact NonstandardRealExt.starLog_le_starLog zero_lt_one (by norm_num)
    have hlogE_nn : 0 ≤ NonstandardRealExt.starLog E := by
      rw [← NonstandardRealExt.starLog_one]
      exact NonstandardRealExt.starLog_le_starLog zero_lt_one hE_ge
    have hlogE'_nn : 0 ≤ NonstandardRealExt.starLog E' := by
      rw [← NonstandardRealExt.starLog_one]
      exact NonstandardRealExt.starLog_le_starLog zero_lt_one hE'_ge
    have hsum_fin : 0 ≤ ArchimedeanClass.mk
        (ε * NonstandardRealExt.starLog ((32 : ℕ) : K) + ε * NonstandardRealExt.starLog E) :=
      le_trans (le_min h32_inf.le hfinE) (min_le_mk_add _ _)
    exact hsum_fin.trans (mk_antitoneOn
      (mul_nonneg hε_pos.le hlogE'_nn)
      (add_nonneg (mul_nonneg hε_pos.le hlog32_nn) (mul_nonneg hε_pos.le hlogE_nn))
      (by nlinarith))
  have hle1 : stdPart (ε * NonstandardRealExt.starLog E) ≤
      stdPart (ε * NonstandardRealExt.starLog E') := by
    have hsum_fin := le_trans (le_min h32_inf.le hfinE') (min_le_mk_add _ _)
    calc
      stdPart (ε * NonstandardRealExt.starLog E)
        ≤ stdPart (ε * NonstandardRealExt.starLog ((32 : ℕ) : K) +
            ε * NonstandardRealExt.starLog E') :=
          stdPart_monotoneOn hfinE hsum_fin (by nlinarith)
      _ = stdPart (ε * NonstandardRealExt.starLog ((32 : ℕ) : K)) +
            stdPart (ε * NonstandardRealExt.starLog E') :=
          stdPart_add h32_inf.le hfinE'
      _ = stdPart (ε * NonstandardRealExt.starLog E') := by rw [h32_std, zero_add]
  have hle2 : stdPart (ε * NonstandardRealExt.starLog E') ≤
      stdPart (ε * NonstandardRealExt.starLog E) := by
    have hsum_fin := le_trans (le_min h32_inf.le hfinE) (min_le_mk_add _ _)
    calc
      stdPart (ε * NonstandardRealExt.starLog E')
        ≤ stdPart (ε * NonstandardRealExt.starLog ((32 : ℕ) : K) +
            ε * NonstandardRealExt.starLog E) :=
          stdPart_monotoneOn hfinE' hsum_fin (by nlinarith)
      _ = stdPart (ε * NonstandardRealExt.starLog ((32 : ℕ) : K)) +
            stdPart (ε * NonstandardRealExt.starLog E) :=
          stdPart_add h32_inf.le hfinE
      _ = stdPart (ε * NonstandardRealExt.starLog E) := by rw [h32_std, zero_add]
  exact le_antisymm hle2 hle1

/-- A hyperbolic translation sending the origin to a point $x_0 \in Y$ preserves the finite
galaxy $Y$ (`main.tex:721`). -/
theorem hyperbolicTranslation_mem_galaxy_iff
    (helem : nonstandardRealLanguage.ElementarilyEquivalent ℝ K)
    {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε)
    (x₀ : HyperbolicFiniteGalaxy K ε) (x : NonstandardHyperbolicPoint K) :
    0 ≤ ArchimedeanClass.mk (ε * (hyperbolicTranslation K helem x₀.1 x).1.1) ↔
      0 ≤ ArchimedeanClass.mk (ε * x.1.1) := by
  let a := hyperbolicTranslation K helem x₀.1 (hyperbolicOrigin K)
  let b := hyperbolicTranslation K helem x₀.1 x
  have ha_fst : a.1.1 = x₀.1.1.1 := by
    let huniq := moebiusPolarTranslationRel_exists_unique K helem
      x₀.1.2 x₀.1.1.2.2.1 x₀.1.1.2.2.2
      (hyperbolicOrigin K).2 (hyperbolicOrigin K).1.2.2.1 (hyperbolicOrigin K).1.2.2.2
    have horig : MoebiusPolarTranslationRel K x₀.1.1.1 x₀.1.1.2.1 0 0 x₀.1.1.1
        (if x₀.1.1.1 = 0 then 0 else x₀.1.1.2.1) :=
      moebiusPolarTranslationRel_origin K x₀.1.1.1 x₀.1.1.2.1
        x₀.1.2 x₀.1.1.2.2.1 x₀.1.1.2.2.2
    exact congrArg (Prod.fst : K × K → K) ((Classical.choose_spec huniq).2
      (x₀.1.1.1, if x₀.1.1.1 = 0 then 0 else x₀.1.1.2.1) horig).symm
  have hb := hyperbolicTranslation_starDistArg_bounds K helem x₀.1 (hyperbolicOrigin K) x
  have hE₀_ge : 1 ≤ hyperbolicStarDistArg K (hyperbolicOrigin K) x :=
    one_le_hyperbolicStarDistArg K _ _
  have hab_ge : 1 ≤ hyperbolicStarDistArg K a b := one_le_hyperbolicStarDistArg K _ _
  have hab_rho : |a.1.1 - b.1.1| ≤ NonstandardRealExt.starLog (hyperbolicStarDistArg K a b) := by
    have hexp_le : NonstandardRealExt.starExp |a.1.1 - b.1.1| ≤ hyperbolicStarDistArg K a b := by
      rw [hyperbolicStarDistArg_def]
      linarith [mul_nonneg
        (sub_nonneg.mpr (NonstandardRealExt.starCos_le_one
          (circleLift K a.1.2 - circleLift K b.1.2)))
        (NonstandardRealExt.starExp_pos (a.1.1 + b.1.1)).le]
    calc
      |a.1.1 - b.1.1| = NonstandardRealExt.starLog (NonstandardRealExt.starExp |a.1.1 - b.1.1|) :=
        (NonstandardRealExt.starLog_starExp _).symm
      _ ≤ NonstandardRealExt.starLog (hyperbolicStarDistArg K a b) :=
        NonstandardRealExt.starLog_le_starLog (NonstandardRealExt.starExp_pos _) hexp_le
  have hE₀_rho :
      x.1.1 ≤ NonstandardRealExt.starLog (hyperbolicStarDistArg K (hyperbolicOrigin K) x) := by
    have hexp_le : NonstandardRealExt.starExp x.1.1 ≤
        hyperbolicStarDistArg K (hyperbolicOrigin K) x := by
      rw [hyperbolicStarDistArg_def]
      have habs_x : |(hyperbolicOrigin K).1.1 - x.1.1| = x.1.1 := by
        simp [hyperbolicOrigin, abs_of_nonneg x.2]
      rw [habs_x]
      linarith [mul_nonneg
        (sub_nonneg.mpr (NonstandardRealExt.starCos_le_one
          (circleLift K (hyperbolicOrigin K).1.2 - circleLift K x.1.2)))
        (NonstandardRealExt.starExp_pos ((hyperbolicOrigin K).1.1 + x.1.1)).le]
    calc
      x.1.1 = NonstandardRealExt.starLog (NonstandardRealExt.starExp x.1.1) :=
        (NonstandardRealExt.starLog_starExp _).symm
      _ ≤ NonstandardRealExt.starLog (hyperbolicStarDistArg K (hyperbolicOrigin K) x) :=
        NonstandardRealExt.starLog_le_starLog (NonstandardRealExt.starExp_pos _) hexp_le
  have hE₀_ub : hyperbolicStarDistArg K (hyperbolicOrigin K) x ≤
      3 * NonstandardRealExt.starExp x.1.1 := by
    rw [hyperbolicStarDistArg_def]
    have habs_x : |(hyperbolicOrigin K).1.1 - x.1.1| = x.1.1 := by
      simp [hyperbolicOrigin, abs_of_nonneg x.2]
    have hadd_x : (hyperbolicOrigin K).1.1 + x.1.1 = x.1.1 := by
      simp [hyperbolicOrigin]
    rw [habs_x, hadd_x]
    have hcos : (1 - NonstandardRealExt.starCos
        (circleLift K (hyperbolicOrigin K).1.2 - circleLift K x.1.2)) *
        NonstandardRealExt.starExp x.1.1 ≤ 2 * NonstandardRealExt.starExp x.1.1 := by
      refine mul_le_mul_of_nonneg_right ?_ (NonstandardRealExt.starExp_pos _).le
      linarith [NonstandardRealExt.neg_one_le_starCos
        (circleLift K (hyperbolicOrigin K).1.2 - circleLift K x.1.2)]
    linarith
  have hab_ub : hyperbolicStarDistArg K a b ≤
      3 * NonstandardRealExt.starExp (a.1.1 + b.1.1) := by
    rw [hyperbolicStarDistArg_def]
    have habs_le : |a.1.1 - b.1.1| ≤ a.1.1 + b.1.1 := by
      rw [abs_le]; constructor <;> linarith [a.2, b.2]
    have hexp_le := NonstandardRealExt.starExp_strictMono.monotone habs_le
    have hcos : (1 - NonstandardRealExt.starCos
        (circleLift K a.1.2 - circleLift K b.1.2)) *
        NonstandardRealExt.starExp (a.1.1 + b.1.1) ≤
        2 * NonstandardRealExt.starExp (a.1.1 + b.1.1) := by
      refine mul_le_mul_of_nonneg_right ?_ (NonstandardRealExt.starExp_pos _).le
      linarith [NonstandardRealExt.neg_one_le_starCos
        (circleLift K a.1.2 - circleLift K b.1.2)]
    linarith
  have hlog96_nn : 0 ≤ NonstandardRealExt.starLog ((96 : ℕ) : K) := by
    rw [← NonstandardRealExt.starLog_one]
    exact NonstandardRealExt.starLog_le_starLog zero_lt_one (by norm_num)
  have hlog96_fin : 0 ≤ ArchimedeanClass.mk (ε * NonstandardRealExt.starLog ((96 : ℕ) : K)) :=
    (starLog_nat_pos_infinitesimal K hε_inf 96).le
  have hlog96_split : NonstandardRealExt.starLog ((32 : ℕ) : K) +
      NonstandardRealExt.starLog ((3 : ℕ) : K) =
      NonstandardRealExt.starLog ((96 : ℕ) : K) := by
    rw [← NonstandardRealExt.starLog_mul (by norm_num) (by norm_num)]
    norm_num
  have hlog_x_ab : NonstandardRealExt.starLog (hyperbolicStarDistArg K (hyperbolicOrigin K) x) ≤
      NonstandardRealExt.starLog ((32 : ℕ) : K) +
        NonstandardRealExt.starLog (hyperbolicStarDistArg K a b) := by
    calc
      NonstandardRealExt.starLog (hyperbolicStarDistArg K (hyperbolicOrigin K) x)
        ≤ NonstandardRealExt.starLog (((32 : ℕ) : K) * hyperbolicStarDistArg K a b) := by
          simpa using NonstandardRealExt.starLog_le_starLog (zero_lt_one.trans_le hE₀_ge) hb.1
      _ = NonstandardRealExt.starLog ((32 : ℕ) : K) +
            NonstandardRealExt.starLog (hyperbolicStarDistArg K a b) :=
          NonstandardRealExt.starLog_mul (by norm_num) (zero_lt_one.trans_le hab_ge)
  have hlog_ab_x : NonstandardRealExt.starLog (hyperbolicStarDistArg K a b) ≤
      NonstandardRealExt.starLog ((32 : ℕ) : K) +
        NonstandardRealExt.starLog (hyperbolicStarDistArg K (hyperbolicOrigin K) x) := by
    calc
      NonstandardRealExt.starLog (hyperbolicStarDistArg K a b)
        ≤ NonstandardRealExt.starLog
            (((32 : ℕ) : K) * hyperbolicStarDistArg K (hyperbolicOrigin K) x) := by
          simpa using NonstandardRealExt.starLog_le_starLog (zero_lt_one.trans_le hab_ge) hb.2
      _ = NonstandardRealExt.starLog ((32 : ℕ) : K) +
            NonstandardRealExt.starLog (hyperbolicStarDistArg K (hyperbolicOrigin K) x) :=
          NonstandardRealExt.starLog_mul (by norm_num) (zero_lt_one.trans_le hE₀_ge)
  constructor
  · intro hb_fin
    have hlog_ab_ub : NonstandardRealExt.starLog (hyperbolicStarDistArg K a b) ≤
        NonstandardRealExt.starLog ((3 : ℕ) : K) + (a.1.1 + b.1.1) := by
      calc
        NonstandardRealExt.starLog (hyperbolicStarDistArg K a b)
          ≤ NonstandardRealExt.starLog
              (((3 : ℕ) : K) * NonstandardRealExt.starExp (a.1.1 + b.1.1)) := by
            simpa using NonstandardRealExt.starLog_le_starLog (zero_lt_one.trans_le hab_ge) hab_ub
        _ = NonstandardRealExt.starLog ((3 : ℕ) : K) + (a.1.1 + b.1.1) := by
            rw [NonstandardRealExt.starLog_mul (by norm_num) (NonstandardRealExt.starExp_pos _),
              NonstandardRealExt.starLog_starExp]
    have hx_le : x.1.1 ≤ NonstandardRealExt.starLog ((96 : ℕ) : K) + (x₀.1.1.1 + b.1.1) := by
      linarith [hE₀_rho, hlog_x_ab, hlog_ab_ub, hlog96_split, ha_fst]
    have hsum_fin : 0 ≤ ArchimedeanClass.mk
        (ε * NonstandardRealExt.starLog ((96 : ℕ) : K) + (ε * x₀.1.1.1 + ε * b.1.1)) :=
      le_trans (le_min hlog96_fin (le_trans (le_min x₀.2 hb_fin) (min_le_mk_add _ _)))
        (min_le_mk_add _ _)
    exact hsum_fin.trans (mk_antitoneOn
      (mul_nonneg hε_pos.le x.2)
      (add_nonneg (mul_nonneg hε_pos.le hlog96_nn)
        (add_nonneg (mul_nonneg hε_pos.le x₀.1.2) (mul_nonneg hε_pos.le b.2)))
      (by nlinarith))
  · intro hx_fin
    have hlog_E₀_ub : NonstandardRealExt.starLog (hyperbolicStarDistArg K (hyperbolicOrigin K) x) ≤
        NonstandardRealExt.starLog ((3 : ℕ) : K) + x.1.1 := by
      calc
        NonstandardRealExt.starLog (hyperbolicStarDistArg K (hyperbolicOrigin K) x)
          ≤ NonstandardRealExt.starLog (((3 : ℕ) : K) * NonstandardRealExt.starExp x.1.1) := by
            simpa using NonstandardRealExt.starLog_le_starLog (zero_lt_one.trans_le hE₀_ge) hE₀_ub
        _ = NonstandardRealExt.starLog ((3 : ℕ) : K) + x.1.1 := by
            rw [NonstandardRealExt.starLog_mul (by norm_num) (NonstandardRealExt.starExp_pos _),
              NonstandardRealExt.starLog_starExp]
    have hb_le : b.1.1 ≤ NonstandardRealExt.starLog ((96 : ℕ) : K) + (x₀.1.1.1 + x.1.1) := by
      have habs_diff : b.1.1 - a.1.1 ≤ |a.1.1 - b.1.1| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith [hab_rho, hlog_ab_x, hlog_E₀_ub, hlog96_split, ha_fst, habs_diff]
    have hsum_fin : 0 ≤ ArchimedeanClass.mk
        (ε * NonstandardRealExt.starLog ((96 : ℕ) : K) + (ε * x₀.1.1.1 + ε * x.1.1)) :=
      le_trans (le_min hlog96_fin (le_trans (le_min x₀.2 hx_fin) (min_le_mk_add _ _)))
        (min_le_mk_add _ _)
    exact hsum_fin.trans (mk_antitoneOn
      (mul_nonneg hε_pos.le b.2)
      (add_nonneg (mul_nonneg hε_pos.le hlog96_nn)
        (add_nonneg (mul_nonneg hε_pos.le x₀.1.2) (mul_nonneg hε_pos.le x.2)))
      (by nlinarith))

/-- Quotient descent of $T_{x_0}$ onto $\mathcal{H}_{0,M}$ for $x_0 \in Y$. -/
noncomputable def hyperbolicAsympTranslationFun
    (helem : nonstandardRealLanguage.ElementarilyEquivalent ℝ K)
    {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε)
    (x₀ : HyperbolicFiniteGalaxy K ε) :
    HyperbolicAsympSpace K hε_pos hε_inf → HyperbolicAsympSpace K hε_pos hε_inf :=
  @SeparationQuotient.lift (HyperbolicFiniteGalaxy K ε)
    (HyperbolicAsympSpace K hε_pos hε_inf)
    (pseudoMetricSpaceHyperbolicFiniteGalaxy K hε_pos hε_inf).toUniformSpace.toTopologicalSpace
    (fun x ↦ HyperbolicAsympSpace.mk K hε_pos hε_inf
      ⟨hyperbolicTranslation K helem x₀.1 x.1,
        (hyperbolicTranslation_mem_galaxy_iff K helem hε_pos hε_inf x₀ x.1).mpr x.2⟩)
    (fun x₁ x₂ h ↦ by
      rw [← dist_eq_zero, HyperbolicAsympSpace.dist_mk,
        hyperbolicTranslation_dist_eq K helem hε_pos hε_inf x₀.1 x₁ x₂]
      change @dist (HyperbolicFiniteGalaxy K ε)
        (pseudoMetricSpaceHyperbolicFiniteGalaxy K hε_pos hε_inf).toDist x₁ x₂ = 0
      rw [← @SeparationQuotient.dist_mk (HyperbolicFiniteGalaxy K ε)
          (pseudoMetricSpaceHyperbolicFiniteGalaxy K hε_pos hε_inf),
        (@SeparationQuotient.mk_eq_mk (HyperbolicFiniteGalaxy K ε)
          (pseudoMetricSpaceHyperbolicFiniteGalaxy K
            hε_pos hε_inf).toUniformSpace.toTopologicalSpace
          x₁ x₂).mpr h,
        dist_self])

theorem hyperbolicAsympTranslationFun_isometry
    (helem : nonstandardRealLanguage.ElementarilyEquivalent ℝ K)
    {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε)
    (x₀ : HyperbolicFiniteGalaxy K ε) :
    Isometry (hyperbolicAsympTranslationFun K helem hε_pos hε_inf x₀) := by
  rw [isometry_iff_dist_eq]
  intro y₁ y₂
  obtain ⟨x₁, rfl⟩ := @SeparationQuotient.surjective_mk _
    (pseudoMetricSpaceHyperbolicFiniteGalaxy K hε_pos hε_inf).toUniformSpace.toTopologicalSpace y₁
  obtain ⟨x₂, rfl⟩ := @SeparationQuotient.surjective_mk _
    (pseudoMetricSpaceHyperbolicFiniteGalaxy K hε_pos hε_inf).toUniformSpace.toTopologicalSpace y₂
  change dist
      (HyperbolicAsympSpace.mk K hε_pos hε_inf
        ⟨hyperbolicTranslation K helem x₀.1 x₁.1,
          (hyperbolicTranslation_mem_galaxy_iff K helem hε_pos hε_inf x₀ x₁.1).mpr x₁.2⟩)
      (HyperbolicAsympSpace.mk K hε_pos hε_inf
        ⟨hyperbolicTranslation K helem x₀.1 x₂.1,
          (hyperbolicTranslation_mem_galaxy_iff K helem hε_pos hε_inf x₀ x₂.1).mpr x₂.2⟩) =
    dist (HyperbolicAsympSpace.mk K hε_pos hε_inf x₁)
      (HyperbolicAsympSpace.mk K hε_pos hε_inf x₂)
  rw [HyperbolicAsympSpace.dist_mk, HyperbolicAsympSpace.dist_mk,
    hyperbolicTranslation_dist_eq K helem hε_pos hε_inf x₀.1 x₁ x₂]

/-- Induced self-isometry of $\mathcal{H}_{0,M}$ sending $[0]$ to $[x_0]$ (`main.tex:721–722`). -/
noncomputable def hyperbolicAsympTranslation
    (helem : nonstandardRealLanguage.ElementarilyEquivalent ℝ K)
    {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε)
    (x₀ : HyperbolicFiniteGalaxy K ε) :
    HyperbolicAsympSpace K hε_pos hε_inf ≃ᵢ HyperbolicAsympSpace K hε_pos hε_inf where
  toEquiv := Equiv.ofBijective (hyperbolicAsympTranslationFun K helem hε_pos hε_inf x₀)
    ⟨(hyperbolicAsympTranslationFun_isometry K helem hε_pos hε_inf x₀).injective, fun y ↦ by
      obtain ⟨z, rfl⟩ := @SeparationQuotient.surjective_mk _
        (pseudoMetricSpaceHyperbolicFiniteGalaxy
          K hε_pos hε_inf).toUniformSpace.toTopologicalSpace y
      let zNorm : HyperbolicFiniteGalaxy K ε :=
        if z.1.1.1 = 0 then ⟨hyperbolicOrigin K, hyperbolicOrigin_mem_galaxy K⟩ else z
      have hzNorm_def : zNorm =
          if z.1.1.1 = 0 then ⟨hyperbolicOrigin K, hyperbolicOrigin_mem_galaxy K⟩ else z := rfl
      have hzNorm_eq : HyperbolicAsympSpace.mk K hε_pos hε_inf zNorm =
          HyperbolicAsympSpace.mk K hε_pos hε_inf z := by
        rw [← dist_eq_zero, HyperbolicAsympSpace.dist_mk]
        by_cases hz0 : z.1.1.1 = 0
        · rw [hzNorm_def, ite_eq_left hz0]
          exact hyperbolicAsympDist_eq_zero_of_rho_eq_zero K hε_pos hε_inf rfl hz0
        · rw [hzNorm_def, ite_eq_right hz0]
          exact hyperbolicAsympDist_self K ε z.1
      have hzNorm_cond : zNorm.1.1.1 = 0 → zNorm.1.1.2.1 = 0 := by
        by_cases hz0 : z.1.1.1 = 0
        · rw [hzNorm_def, ite_eq_left hz0]; intro _; rfl
        · rw [hzNorm_def, ite_eq_right hz0]; intro h; exact absurd h hz0
      obtain ⟨⟨rK, tK⟩, hrK_nn, htK_nn, htK_lt, hrel⟩ :=
        moebiusPolarTranslationRel_surjective K helem
          x₀.1.2 x₀.1.1.2.2.1 x₀.1.1.2.2.2
          zNorm.1.2 zNorm.1.1.2.2.1 zNorm.1.1.2.2.2 hzNorm_cond
      let w : NonstandardHyperbolicPoint K :=
        ⟨⟨rK, ⟨tK, htK_nn, htK_lt⟩⟩, hrK_nn⟩
      let huniq := moebiusPolarTranslationRel_exists_unique K helem
        x₀.1.2 x₀.1.1.2.2.1 x₀.1.1.2.2.2 w.2 w.1.2.2.1 w.1.2.2.2
      have hpair := ((Classical.choose_spec huniq).2 (zNorm.1.1.1, zNorm.1.1.2.1) hrel).symm
      have hw : hyperbolicTranslation K helem x₀.1 w = zNorm.1 := by
        have hfst : (hyperbolicTranslation K helem x₀.1 w).1.1 = zNorm.1.1.1 :=
          congrArg (Prod.fst : K × K → K) hpair
        have hsnd : (hyperbolicTranslation K helem x₀.1 w).1.2.1 = zNorm.1.1.2.1 :=
          congrArg (Prod.snd : K × K → K) hpair
        exact Subtype.ext (Prod.ext hfst (Subtype.ext hsnd))
      have hw_gal : 0 ≤ ArchimedeanClass.mk (ε * w.1.1) :=
        (hyperbolicTranslation_mem_galaxy_iff K helem hε_pos hε_inf x₀ w).mp (hw ▸ zNorm.2)
      refine ⟨HyperbolicAsympSpace.mk K hε_pos hε_inf ⟨w, hw_gal⟩, ?_⟩
      change HyperbolicAsympSpace.mk K hε_pos hε_inf
        ⟨hyperbolicTranslation K helem x₀.1 w,
          (hyperbolicTranslation_mem_galaxy_iff K helem hε_pos hε_inf x₀ w).mpr hw_gal⟩ =
        HyperbolicAsympSpace.mk K hε_pos hε_inf z
      rw [← hzNorm_eq]
      congr 1
      exact Subtype.ext hw⟩
  isometry_toFun := hyperbolicAsympTranslationFun_isometry K helem hε_pos hε_inf x₀

theorem hyperbolicAsympTranslation_origin
    (helem : nonstandardRealLanguage.ElementarilyEquivalent ℝ K)
    {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε)
    (x₀ : HyperbolicFiniteGalaxy K ε) :
    hyperbolicAsympTranslation K helem hε_pos hε_inf x₀
      (HyperbolicAsympSpace.mk K hε_pos hε_inf
        ⟨hyperbolicOrigin K, hyperbolicOrigin_mem_galaxy K⟩) =
      HyperbolicAsympSpace.mk K hε_pos hε_inf x₀ := by
  change HyperbolicAsympSpace.mk K hε_pos hε_inf
    ⟨hyperbolicTranslation K helem x₀.1 (hyperbolicOrigin K),
      (hyperbolicTranslation_mem_galaxy_iff K helem hε_pos hε_inf x₀
        (hyperbolicOrigin K)).mpr (hyperbolicOrigin_mem_galaxy K)⟩ =
    HyperbolicAsympSpace.mk K hε_pos hε_inf x₀
  rw [← dist_eq_zero, HyperbolicAsympSpace.dist_mk]
  exact hyperbolicTranslation_origin_dist K helem hε_pos hε_inf x₀.1

/-- **Theorem 6.1** (`main.tex:712–725`): for any nonstandard model $M$ elementarily equivalent to
$\mathbb{R}$ (in particular, any saturated model of the nonstandard reals) and any positive
infinitesimal $\varepsilon$, the asymptotic space $\mathcal{H}_{0, M}$ is a homogeneous metric
space: for any $y_1, y_2 \in \mathcal{H}_{0, M}$ there exists an isometric equivalence
$g : \mathcal{H}_{0, M} \simeqᵢ \mathcal{H}_{0, M}$ with $g(y_1) = y_2$. -/
theorem theorem_6_1_isometry_transitive
    (helem : nonstandardRealLanguage.ElementarilyEquivalent ℝ K)
    {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε)
    (y₁ y₂ : HyperbolicAsympSpace K hε_pos hε_inf) :
    ∃ g : HyperbolicAsympSpace K hε_pos hε_inf ≃ᵢ HyperbolicAsympSpace K hε_pos hε_inf,
      g y₁ = y₂ := by
  obtain ⟨x₁, rfl⟩ := @SeparationQuotient.surjective_mk _
    (pseudoMetricSpaceHyperbolicFiniteGalaxy K hε_pos hε_inf).toUniformSpace.toTopologicalSpace y₁
  obtain ⟨x₂, rfl⟩ := @SeparationQuotient.surjective_mk _
    (pseudoMetricSpaceHyperbolicFiniteGalaxy K hε_pos hε_inf).toUniformSpace.toTopologicalSpace y₂
  let g₁ := hyperbolicAsympTranslation K helem hε_pos hε_inf x₁
  let g₂ := hyperbolicAsympTranslation K helem hε_pos hε_inf x₂
  refine ⟨g₁.symm.trans g₂, ?_⟩
  simp only [IsometryEquiv.trans_apply]
  change g₂ (g₁.symm (HyperbolicAsympSpace.mk K hε_pos hε_inf x₁)) =
    HyperbolicAsympSpace.mk K hε_pos hε_inf x₂
  have h1 : g₁.symm (HyperbolicAsympSpace.mk K hε_pos hε_inf x₁) =
      HyperbolicAsympSpace.mk K hε_pos hε_inf
        ⟨hyperbolicOrigin K, hyperbolicOrigin_mem_galaxy K⟩ := by
    rw [IsometryEquiv.symm_apply_eq]
    exact (hyperbolicAsympTranslation_origin K helem hε_pos hε_inf x₁).symm
  rw [h1]
  exact hyperbolicAsympTranslation_origin K helem hε_pos hε_inf x₂

end Homogeneity

end Papers.arxiv_2604_13089
