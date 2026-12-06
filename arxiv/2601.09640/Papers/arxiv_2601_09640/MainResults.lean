module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Miller and Rémi A. Chou,
"Secret Sharing with Additive Access Structures from Correlated Random Variables",
arXiv:2601.09640 (v1), https://arxiv.org/abs/2601.09640. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_09640.ConverseAndCapacity
public import Papers.arxiv_2601_09640.RateQuantization

import Papers.arxiv_2601_09640.UniversalAchievability

/-!
# Secret Capacity for Threshold Additive Access Structures and Concrete Witnesses

Formalization of the secret capacity results of Miller and Chou, "Secret Sharing with Additive
Access Structures from Correlated Random Variables" (arXiv:2601.09640v1, Section III and
Appendix):

- Single-time secret capacity predicate `IsAASSecretCapacityAt` and Appendix Proposition 1
  (lines 1017–1020) at any individual time step $t$ where $(\mathbb{A}_t, \mathbb{U}_t)$ forms a
  threshold access structure (`isAASSecretCapacityAt_threshold_privateKeyDMS`), as well as the
  full-horizon tuple form (`isAASCapacityTuple_threshold_privateKeyDMS`).
- Section III Theorem 3 (lines 198–204) for general and uniform Threshold Additive Access Structures
  (`isAASCapacityTuple_thresholdAAS_privateKeyDMS`,
  `isAASCapacityTuple_thresholdAAS_uniformPrivateKeyDMS_entropy`,
  `isAASCapacityTuple_thresholdAAS_uniformPrivateKeyDMS`).
- Concrete non-degenerate 4-participant, 2-step binary-key witness (`exampleThresholdAAS`,
  `isAASCapacityTuple_exampleThresholdAAS`, `exampleThresholdAAS_capacity_pos`).
-/

public section
noncomputable section

namespace Papers.arxiv_2601_09640

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

section ThresholdCapacityAndWitness
variable {L K Y : Type*} {X : L → Type*} {T : ℕ}

/-- **Single-step Secret Capacity at time $t$ for an Additive Access Structure**
(Appendix Proposition 1, lines 1017–1020 of Miller–Chou, arXiv:2601.09640v1):
$C \in \mathbb{R}$ is the secret capacity at time step $t \in \mathrm{Fin}\,T$ for `(p, aas)` if
there exists an achievable rate tuple $R$ with $R_t = C$ and every achievable rate tuple $R'$
satisfies $R'_t \le C$. -/
def IsAASSecretCapacityAt [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (t : Fin T) (C : ℝ) : Prop :=
  (∃ R : Fin T → ℝ, IsAchievableAASRateTuple p aas R ∧ R t = C) ∧
    ∀ R : Fin T → ℝ, IsAchievableAASRateTuple p aas R → R t ≤ C

/-- Definitional unfolding of `IsAASSecretCapacityAt`. -/
lemma isAASSecretCapacityAt_def [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (t : Fin T) (C : ℝ) :
    IsAASSecretCapacityAt p aas t C =
      ((∃ R : Fin T → ℝ, IsAchievableAASRateTuple p aas R ∧ R t = C) ∧
        ∀ R : Fin T → ℝ, IsAchievableAASRateTuple p aas R → R t ≤ C) := by rfl

@[grind =] lemma isAASSecretCapacityAt_iff [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    {p : PMF (Y × (∀ l : L, X l))} {aas : AdditiveAccessStructure L T}
    {t : Fin T} {C : ℝ} :
    IsAASSecretCapacityAt p aas t C ↔
      (∃ R : Fin T → ℝ, IsAchievableAASRateTuple p aas R ∧ R t = C) ∧
        ∀ R : Fin T → ℝ, IsAchievableAASRateTuple p aas R → R t ≤ C := by rfl

/-- Secret capacity at time $t$ is unique whenever it exists. -/
theorem IsAASSecretCapacityAt.unique [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    {p : PMF (Y × (∀ l : L, X l))} {aas : AdditiveAccessStructure L T}
    {t : Fin T} {C₁ C₂ : ℝ}
    (h₁ : IsAASSecretCapacityAt p aas t C₁) (h₂ : IsAASSecretCapacityAt p aas t C₂) :
    C₁ = C₂ := by
  obtain ⟨⟨R₁, hR₁, rfl⟩, hle₁⟩ := h₁
  obtain ⟨⟨R₂, hR₂, rfl⟩, hle₂⟩ := h₂
  exact le_antisymm (hle₂ R₁ hR₁) (hle₁ R₂ hR₂)

/-- Every coordinate $C_t$ of an `IsAASCapacityTuple p aas C` is the single-step secret capacity at
time $t$. -/
theorem isAASSecretCapacityAt_of_isAASCapacityTuple [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    {p : PMF (Y × (∀ l : L, X l))} {aas : AdditiveAccessStructure L T} {C : Fin T → ℝ}
    (hC : IsAASCapacityTuple p aas C) (t : Fin T) :
    IsAASSecretCapacityAt p aas t (C t) := by
  rw [isAASCapacityTuple_def] at hC
  exact ⟨⟨C, hC.1, rfl⟩, fun R hR ↦ hC.2 R hR t⟩

/-- Under `privateKeyDMS L pX`, at any single time step $t$ where
$\mathbb{A}_t = \mathrm{thresholdAuth}(u)$ and $\mathbb{U}_t = \mathrm{thresholdUnauth}(v)$
with $v \le u \le |\mathcal{L}|$, `achievableAASRateAt` evaluates to $H(X)\,(u - v)$
(Appendix Proposition 1, lines 1024–1038). -/
theorem achievableAASRateAt_threshold_privateKeyDMS [Fintype L] [DecidableEq L]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    (pX : PMF K) (aas : AdditiveAccessStructure L T)
    (t : Fin T) {u v : ℕ} (hAuth : aas.auth t = thresholdAuth u)
    (hUnauth : aas.unauth t = thresholdUnauth v) (hu : u ≤ Fintype.card L) (hvu : v ≤ u) :
    achievableAASRateAt (privateKeyDMS L pX) aas t (hUnauth ▸ thresholdUnauth_nonempty v) =
      pmfShannonEntropyReal pX * ((u : ℝ) - (v : ℝ)) := by
  have hmax : maxAuthCondEntropy (privateKeyDMS L pX) aas t =
      (thresholdAuth (L := L) u).sup' ((thresholdAuth_nonempty_iff (L := L) u).mpr hu)
        (dmsCondEntropy (privateKeyDMS L pX)) := by simp only [maxAuthCondEntropy_def, hAuth]
  have hmin : minUnauthCondEntropyAt (privateKeyDMS L pX) aas t
        (hUnauth ▸ thresholdUnauth_nonempty v) =
      (thresholdUnauth (L := L) v).inf' (thresholdUnauth_nonempty v)
        (dmsCondEntropy (privateKeyDMS L pX)) := by
    simp only [minUnauthCondEntropyAt_def, hUnauth]
  rw [achievableAASRateAt_def, hmin, hmax]
  exact threshold_achievableRate_privateKeyDMS pX hu hvu

/-- Under `privateKeyDMS L pX`, at any time step $t$ where
$\mathbb{A}_t = \mathrm{thresholdAuth}(u)$ and $\mathbb{U}_t = \mathrm{thresholdUnauth}(v)$
with $v \le u \le |\mathcal{L}|$, `achievableAASRate` evaluates to $H(X)\,(u - v)$
(Appendix Proposition 1, lines 1024–1038). -/
theorem achievableAASRate_threshold_privateKeyDMS [Fintype L] [DecidableEq L]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    (pX : PMF K) (aas : AdditiveAccessStructure L T) (hU : ∀ t : Fin T, (aas.unauth t).Nonempty)
    (t : Fin T) {u v : ℕ} (hAuth : aas.auth t = thresholdAuth u)
    (hUnauth : aas.unauth t = thresholdUnauth v) (hu : u ≤ Fintype.card L) (hvu : v ≤ u) :
    achievableAASRate (privateKeyDMS L pX) aas hU t =
      pmfShannonEntropyReal pX * ((u : ℝ) - (v : ℝ)) := by
  have h := achievableAASRateAt_threshold_privateKeyDMS pX aas t hAuth hUnauth hu hvu
  simpa only [achievableAASRate_def, achievableAASRateAt_def,
    minUnauthCondEntropy_def, minUnauthCondEntropyAt_def] using h

/-- **Appendix Proposition 1 (single-time-$t$ form, lines 1017–1020)**
of Miller–Chou, arXiv:2601.09640v1: given any AAS under `privateKeyDMS L pX`, at any single time
step $t$ where $(\mathbb{A}_t, \mathbb{U}_t)$ forms a threshold access structure
$\mathbb{A}_t = \{\mathcal{A} \subseteq \mathcal{L} : |\mathcal{A}| \ge u\}$ and
$\mathbb{U}_t = \{\mathcal{U} \subseteq \mathcal{L} : |\mathcal{U}| \le v\}$, the secret
capacity at time $t$ is $R_t = H(X)\,(u - v)$. -/
theorem isAASSecretCapacityAt_threshold_privateKeyDMS [Fintype L]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    (pX : PMF K) (aas : AdditiveAccessStructure L T)
    (t : Fin T) {u v : ℕ} (hAuth : aas.auth t = thresholdAuth u)
    (hUnauth : aas.unauth t = thresholdUnauth v) :
    IsAASSecretCapacityAt (privateKeyDMS L pX) aas t
      (pmfShannonEntropyReal pX * ((u : ℝ) - (v : ℝ))) := by
  classical
  have hu : u ≤ Fintype.card L :=
    (thresholdAuth_nonempty_iff (L := L) u).mp (hAuth ▸ aas.auth_nonempty t)
  have hvu : v < u :=
    (disjoint_thresholdAuth_thresholdUnauth_iff hu).mp (hAuth ▸ hUnauth ▸ aas.disjoint t)
  let Rstar : Fin T → ℝ := posAchievableAASRate (privateKeyDMS L pX) aas
  have hRstar_ach : IsAchievableAASRateTuple (privateKeyDMS L pX) aas Rstar :=
    isAchievableAASRateTuple_posAchievableAASRate_universal (privateKeyDMS L pX) aas
  have htU : (aas.unauth t).Nonempty := hUnauth ▸ thresholdUnauth_nonempty v
  have hRstar_t : Rstar t = pmfShannonEntropyReal pX * ((u : ℝ) - (v : ℝ)) := by
    dsimp only [Rstar]
    rw [posAchievableAASRate_eq_max_zero_of_nonempty (privateKeyDMS L pX) aas t htU,
      achievableAASRateAt_threshold_privateKeyDMS pX aas t hAuth hUnauth hu hvu.le]
    exact max_eq_right
      (mul_nonneg (pmfShannonEntropyReal_nonneg pX) (sub_nonneg.mpr (Nat.cast_le.mpr hvu.le)))
  exact ⟨⟨Rstar, hRstar_ach, hRstar_t⟩, fun R hR ↦
    hR.rate_le_threshold_privateKeyDMS t hAuth hUnauth hu hvu.le⟩

/-- **Appendix Proposition 1 (uniform private-key distribution in $\log |K|$ form)** at a single
time step $t$: $R_t = \log |K| \cdot (u - v)$. -/
theorem isAASSecretCapacityAt_threshold_uniformPrivateKeyDMS [Fintype L]
    [Fintype K] [Nonempty K] [MeasurableSpace K] [MeasurableSingletonClass K]
    (aas : AdditiveAccessStructure L T)
    (t : Fin T) {u v : ℕ} (hAuth : aas.auth t = thresholdAuth u)
    (hUnauth : aas.unauth t = thresholdUnauth v) :
    IsAASSecretCapacityAt (uniformPrivateKeyDMS L K) aas t
      (Real.log (Fintype.card K : ℝ) * ((u : ℝ) - (v : ℝ))) := by
  rw [uniformPrivateKeyDMS_def]
  simpa [pmfShannonEntropyReal_uniformFintype] using
    isAASSecretCapacityAt_threshold_privateKeyDMS (PMF.uniformFintype K) aas t hAuth hUnauth

/-- **Appendix Proposition 1 (full-tuple form, lines 1017–1067)**
of Miller–Chou, arXiv:2601.09640v1: for an AAS under `privateKeyDMS L pX` with threshold structure
$(u_t, v_t)$ at each step $t$ ($v_t \le u_t \le |\mathcal{L}|$), the secret capacity tuple is
$R_t = H(X)\,(u_t - v_t)$. -/
theorem isAASCapacityTuple_threshold_privateKeyDMS [Fintype L]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    (pX : PMF K) (aas : AdditiveAccessStructure L T) (u v : Fin T → ℕ)
    (hAuth : ∀ t : Fin T, aas.auth t = thresholdAuth (u t))
    (hUnauth : ∀ t : Fin T, aas.unauth t = thresholdUnauth (v t))
    (hu : ∀ t : Fin T, u t ≤ Fintype.card L) (hvu : ∀ t : Fin T, v t ≤ u t) :
    IsAASCapacityTuple (privateKeyDMS L pX) aas
      (fun t ↦ pmfShannonEntropyReal pX * ((u t : ℝ) - (v t : ℝ))) := by
  classical
  have hU : ∀ t : Fin T, (aas.unauth t).Nonempty := fun t ↦ by
    rw [hUnauth t]; exact thresholdUnauth_nonempty (v t)
  have hrate_eq : achievableAASRate (privateKeyDMS L pX) aas hU =
      fun t ↦ pmfShannonEntropyReal pX * ((u t : ℝ) - (v t : ℝ)) :=
    funext fun t ↦ achievableAASRate_threshold_privateKeyDMS pX aas hU t
      (hAuth t) (hUnauth t) (hu t) (hvu t)
  have hgap : ∀ t : Fin T, 0 ≤ achievableAASRate (privateKeyDMS L pX) aas hU t := fun t ↦ by
    rw [hrate_eq]
    exact mul_nonneg (pmfShannonEntropyReal_nonneg pX) (sub_nonneg.mpr (Nat.cast_le.mpr (hvu t)))
  rw [isAASCapacityTuple_def]
  refine ⟨hrate_eq ▸ isAchievableAASRateTuple_achievableAASRate_universal
      (privateKeyDMS L pX) aas hU hgap,
    fun R hR t ↦ hR.rate_le_threshold_privateKeyDMS t (hAuth t) (hUnauth t) (hu t) (hvu t)⟩

/-- For any `taas : ThresholdAAS L T` under `privateKeyDMS L pX`, `achievableAASRate` at time step
$t$ equals $H(X)\,(f_1(t) - f_2(t))$. -/
theorem achievableAASRate_thresholdAAS_privateKeyDMS [Fintype L] [DecidableEq L]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    (pX : PMF K) (taas : ThresholdAAS L T) (t : Fin T) :
    achievableAASRate (privateKeyDMS L pX) taas.toAdditiveAccessStructure
        taas.unauth_nonempty t =
      pmfShannonEntropyReal pX * ((taas.f₁ t : ℝ) - (taas.f₂ t : ℝ)) :=
  achievableAASRate_threshold_privateKeyDMS pX taas.toAdditiveAccessStructure
    taas.unauth_nonempty t (taas.auth_eq t) (taas.unauth_eq t)
    (taas.f₁_le_card t) (taas.f₂_lt_f₁ t).le

/-- **Theorem 3 (general private-key distribution `pX`)** of Miller–Chou,
arXiv:2601.09640v1: for any `taas : ThresholdAAS L T` and `pX : PMF K`, the secret capacity tuple
under `privateKeyDMS L pX` is $R_t = H(X)\,(f_1(t) - f_2(t))$. -/
theorem isAASCapacityTuple_thresholdAAS_privateKeyDMS [Fintype L]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    (pX : PMF K) (taas : ThresholdAAS L T) :
    IsAASCapacityTuple (privateKeyDMS L pX) taas.toAdditiveAccessStructure
      (fun t ↦ pmfShannonEntropyReal pX * ((taas.f₁ t : ℝ) - (taas.f₂ t : ℝ))) :=
  isAASCapacityTuple_threshold_privateKeyDMS pX taas.toAdditiveAccessStructure
    taas.f₁ taas.f₂ taas.auth_eq taas.unauth_eq taas.f₁_le_card (fun t ↦ (taas.f₂_lt_f₁ t).le)

/-- **Theorem 3 (uniform private-key distribution in Shannon-entropy form)** of Miller–Chou,
arXiv:2601.09640v1. -/
theorem isAASCapacityTuple_thresholdAAS_uniformPrivateKeyDMS_entropy [Fintype L]
    [Fintype K] [Nonempty K] [MeasurableSpace K] [MeasurableSingletonClass K]
    (taas : ThresholdAAS L T) :
    IsAASCapacityTuple (uniformPrivateKeyDMS L K) taas.toAdditiveAccessStructure
      (fun t ↦ pmfShannonEntropyReal (PMF.uniformFintype K) *
        ((taas.f₁ t : ℝ) - (taas.f₂ t : ℝ))) := by
  rw [uniformPrivateKeyDMS_def]
  exact isAASCapacityTuple_thresholdAAS_privateKeyDMS (PMF.uniformFintype K) taas

/-- **Theorem 3 (uniform private-key distribution in $\log |K|$ form)**
of Miller–Chou, arXiv:2601.09640v1: $R_t = \log |K| \cdot (f_1(t) - f_2(t))$. -/
theorem isAASCapacityTuple_thresholdAAS_uniformPrivateKeyDMS [Fintype L]
    [Fintype K] [Nonempty K] [MeasurableSpace K] [MeasurableSingletonClass K]
    (taas : ThresholdAAS L T) :
    IsAASCapacityTuple (uniformPrivateKeyDMS L K) taas.toAdditiveAccessStructure
      (fun t ↦ Real.log (Fintype.card K : ℝ) * ((taas.f₁ t : ℝ) - (taas.f₂ t : ℝ))) := by
  simpa [pmfShannonEntropyReal_uniformFintype] using
    isAASCapacityTuple_thresholdAAS_uniformPrivateKeyDMS_entropy (K := K) taas

/-- Concrete non-degenerate 4-participant (`Fin 4`), 2-step (`T = 2`) Threshold Additive Access
Structure with thresholds $f_1 = (3, 2)$ and $f_2 = (1, 1)$. -/
def exampleThresholdAAS : ThresholdAAS (Fin 4) 2 :=
  ThresholdAAS.mkOfThresholds ![3, 2] ![1, 1]
    (fun t ↦ by fin_cases t <;> decide) (fun t ↦ by fin_cases t <;> decide)
    (fun s t hst ↦ by fin_cases s <;> fin_cases t <;> revert hst <;> decide)
    (fun s t hst ↦ by fin_cases s <;> fin_cases t <;> revert hst <;> decide)

@[simp, grind =] lemma exampleThresholdAAS_f₁_zero : exampleThresholdAAS.f₁ 0 = 3 := by
  exact congrFun (ThresholdAAS.mkOfThresholds_f₁ ![3, 2] ![1, 1] _ _ _ _) 0
@[simp, grind =] lemma exampleThresholdAAS_f₁_one : exampleThresholdAAS.f₁ 1 = 2 := by
  exact congrFun (ThresholdAAS.mkOfThresholds_f₁ ![3, 2] ![1, 1] _ _ _ _) 1
@[simp, grind =] lemma exampleThresholdAAS_f₂_zero : exampleThresholdAAS.f₂ 0 = 1 := by
  exact congrFun (ThresholdAAS.mkOfThresholds_f₂ ![3, 2] ![1, 1] _ _ _ _) 0
@[simp, grind =] lemma exampleThresholdAAS_f₂_one : exampleThresholdAAS.f₂ 1 = 1 := by
  exact congrFun (ThresholdAAS.mkOfThresholds_f₂ ![3, 2] ![1, 1] _ _ _ _) 1

/-- Exact secret capacity tuple for `exampleThresholdAAS` with binary uniform private keys. -/
theorem isAASCapacityTuple_exampleThresholdAAS :
    IsAASCapacityTuple (uniformPrivateKeyDMS (Fin 4) Bool)
      exampleThresholdAAS.toAdditiveAccessStructure
      (fun t ↦ Real.log 2 *
        ((exampleThresholdAAS.f₁ t : ℝ) - (exampleThresholdAAS.f₂ t : ℝ))) := by
  simpa [Fintype.card_bool] using
    isAASCapacityTuple_thresholdAAS_uniformPrivateKeyDMS (K := Bool) exampleThresholdAAS

/-- Every time step $t \in \mathrm{Fin}\,2$ of `exampleThresholdAAS` under binary uniform private
keys has strictly positive secret capacity ($2 \log 2 > 0$ at $t = 0$ and $\log 2 > 0$ at
$t = 1$). -/
theorem exampleThresholdAAS_capacity_pos (t : Fin 2) :
    0 < Real.log 2 * ((exampleThresholdAAS.f₁ t : ℝ) - (exampleThresholdAAS.f₂ t : ℝ)) := by
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one, exampleThresholdAAS_f₁_zero,
    exampleThresholdAAS_f₂_zero, exampleThresholdAAS_f₁_one, exampleThresholdAAS_f₂_one,
    Nat.cast_ofNat, Nat.cast_one] <;> linarith

/-- Concrete 4-participant (`Fin 4`), 2-step (`T = 2`) Additive Access Structure whose step `0` is
threshold `(3, 1)` while step `1` has $\mathbb{U}_1 = \emptyset$, witnessing Proposition 1 at step
`0` without global nonemptiness of $\mathbb{U}_s$. -/
def examplePartiallyEmptyUnauthAAS : AdditiveAccessStructure (Fin 4) 2 where
  auth := ![thresholdAuth 3, Finset.univ]
  unauth := ![thresholdUnauth 1, ∅]
  auth_strictMono := fun s t hst ↦ by
    fin_cases s <;> fin_cases t <;> try exact absurd hst (by decide)
    exact ⟨fun _ _ ↦ Finset.mem_univ _, fun h ↦
      absurd (mem_thresholdAuth_iff.mp (h (Finset.mem_univ (∅ : Finset (Fin 4))))) (by simp)⟩
  auth_nonempty := fun t ↦ by
    fin_cases t
    · exact (thresholdAuth_nonempty_iff 3).mpr (by decide)
    · exact ⟨Finset.univ, Finset.mem_univ _⟩
  unauth_antitone := fun s t hst ↦ by
    fin_cases s <;> fin_cases t <;> try exact absurd hst (by decide)
    · exact Finset.Subset.refl _
    · simp
    · exact Finset.Subset.refl _
  auth_upward := fun t A B hA hAB ↦ by
    fin_cases t
    · exact mem_thresholdAuth_iff.mpr
        ((mem_thresholdAuth_iff.mp hA).trans (Finset.card_le_card hAB))
    · exact Finset.mem_univ _
  disjoint := fun t ↦ by
    fin_cases t
    · exact (disjoint_thresholdAuth_thresholdUnauth_iff (by decide)).mpr (by decide)
    · exact Finset.disjoint_empty_right _

/-- At step `1`, `examplePartiallyEmptyUnauthAAS` has empty unauthorized family $\mathbb{U}_1 =
\emptyset$. -/
theorem examplePartiallyEmptyUnauthAAS_unauth_one_empty :
    examplePartiallyEmptyUnauthAAS.unauth 1 = ∅ := by rfl

/-- Single-step Proposition 1 witness on `examplePartiallyEmptyUnauthAAS` at step `0`:
secret capacity at $t = 0$ is $2 \log 2$ despite $\mathbb{U}_1 = \emptyset$. -/
theorem isAASSecretCapacityAt_examplePartiallyEmptyUnauthAAS :
    IsAASSecretCapacityAt (uniformPrivateKeyDMS (Fin 4) Bool)
      examplePartiallyEmptyUnauthAAS 0 (Real.log 2 * ((3 : ℕ) - (1 : ℕ))) := by
  simpa [Fintype.card_bool] using
    isAASSecretCapacityAt_threshold_uniformPrivateKeyDMS (K := Bool)
      examplePartiallyEmptyUnauthAAS 0 (u := 3) (v := 1) rfl rfl

end ThresholdCapacityAndWitness
end Papers.arxiv_2601_09640
end
