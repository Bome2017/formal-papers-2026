module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Miller and Rémi A. Chou,
"Secret Sharing with Additive Access Structures from Correlated Random Variables",
arXiv:2601.09640 (v1), https://arxiv.org/abs/2601.09640. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_09640.VariationalDistance

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Additive Access Structures, Secret Sharing Strategies, and Achievable Rate Tuples

Core definitions and foundational lemmas for secret sharing with Additive Access Structures (AAS)
from correlated random variables over a discrete memoryless source (Miller and Chou,
arXiv:2601.09640v1, Sections I–III):

1. **Additive Access Structures (`AdditiveAccessStructure`, Definition 1)**:
   time-indexed authorized and unauthorized coalition families $(\mathbb{A}_t, \mathbb{U}_t)_{t}$,
   boundary extensions `authWithZero` ($\mathbb{A}_0 = \emptyset$) and `unauthWithZero`
   ($\mathbb{U}_0 = 2^{\mathcal{L}}$), strict monotonicity and finite horizon bound
   $T \le 2^{|\mathcal{L}|}$ (`horizon_le_two_pow_card`), and the 4-participant introductory
   example (`introExampleAAS`).
2. **Threshold Additive Access Structures (`ThresholdAAS`, Definition 4)**:
   cardinality-threshold families `thresholdAuth` and `thresholdUnauth`, threshold order
   characterizations, and `ThresholdAAS` parameterized by $(f_1, f_2)$.
3. **Discrete Memoryless Source (DMS) projections and entropies (Sections II–III)**:
   single-letter and $n$-block dealer and coalition projections (`dmsDealerRV`, `dmsCoalitionRV`,
   `dmsBlockPMF`, `dmsBlockDealerRV`, `dmsBlockCoalitionRV`) and single-letter conditional
   entropies and conditional mutual information (`dmsCondEntropy`, `dmsCondMutualInfo`).
4. **Secret Sharing Strategies and Achievable Rate Tuples (`AASStrategy`, Definitions 2–3)**:
   recursive step-by-step dealer encoding (`dealerSecret`, `dealerMsg`), direct encoding
   constructor (`AASStrategy.ofDirectEncoding`), induced block random variables (`secretRV`,
   `msgRV`, `msgHistoryRV`, `decodedSecretRV`), performance metrics (`decodingErrorProb`,
   `secrecyLeakage`, `uniformityDeficit`, `secretRate`), achievable rate tuples
   (`IsAchievableAASRateTuple`), and capacity tuples (`IsAASCapacityTuple`).

## Main declarations

- `AdditiveAccessStructure`, `AdditiveAccessStructure.authWithZero`,
  `AdditiveAccessStructure.unauthWithZero`, `AdditiveAccessStructure.horizon_le_two_pow_card`,
  `introExampleAAS`.
- `thresholdAuth`, `thresholdUnauth`, `ThresholdAAS`, `ThresholdAAS.mkOfThresholds`.
- `dmsDealerRV`, `dmsCoalitionRV`, `dmsBlockPMF`, `dmsBlockDealerRV`, `dmsBlockCoalitionRV`,
  `dmsCondEntropy`, `dmsCondMutualInfo`.
- `AASStrategy`, `AASStrategy.dealerSecret`, `AASStrategy.dealerMsg`,
  `AASStrategy.ofDirectEncoding`, `decodingErrorProb`, `secrecyLeakage`, `uniformityDeficit`,
  `AASStrategy.secretRate`, `IsAchievableAASRateTuple`, `IsAASCapacityTuple`.

## Source correspondence

In `main.tex`:
- Section I introductory example (lines 100–102): `introExampleAAS`,
  `introExampleAAS_auth_zero`, `introExampleAAS_auth_one`, `introExampleAAS_unauth_zero`,
  `introExampleAAS_unauth_one`, `introExampleAAS_unauth_nonempty`,
  `AdditiveAccessStructure.horizon_le_two_pow_card`.
- Definition 1 (`\label{AAS Definition}`, `\label{AAS Definition: 1}`,
  `\label{AAS Definition: 2}`, `\label{AAS Definition: 3}`, lines 121–131):
  `AdditiveAccessStructure`, `AdditiveAccessStructure.authWithZero`,
  `AdditiveAccessStructure.strictMono_authWithZero`,
  `AdditiveAccessStructure.unauthWithZero`,
  `AdditiveAccessStructure.antitone_unauthWithZero`.
- Definition 2 (lines 132–151): `dmsDealerRV`, `dmsCoalitionRV`, `dmsBlockPMF`,
  `dmsBlockDealerRV`, `dmsBlockCoalitionRV`, `AASStrategy`, `AASStrategy.dealerSecret`,
  `AASStrategy.dealerMsg`, `AASStrategy.dealerSecret_eq`, `AASStrategy.dealerMsg_eq`.
- Definition 3 (`\label{Achievability Definition}`,
  `\label{Achievability Definition: Reliability}`, `\label{Achievability Definition: Secrecy}`,
  `\label{Achievability Definition: Secret Uniformity}`, lines 153–164):
  `decodingErrorProb`, `secrecyLeakage`, `uniformityDeficit`, `AASStrategy.secretRate`,
  `IsAchievableAASRateTuple`, `isAchievableAASRateTuple_iff_sup'`, `IsAASCapacityTuple`.
- Definition 4 (`\label{Threshold AAS}`, lines 194–196): `thresholdAuth`, `thresholdUnauth`,
  `ThresholdAAS`, `ThresholdAAS.f₂_lt_f₁`, `ThresholdAAS.strictAnti_f₁`,
  `ThresholdAAS.antitone_f₂`, `ThresholdAAS.mkOfThresholds`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2601_09640
open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory
/-! ### 2. Additive Access Structures (Definition 1 and Introductory Example) -/
section AdditiveAccessStructure
variable {L : Type*} {T : ℕ}
/-- **Additive Access Structure (AAS)** over participant type `L` and time horizon `T`
(`\label{AAS Definition}` in Miller–Chou, arXiv:2601.09640): a sequence of pairs
$(\mathbb{A}_t, \mathbb{U}_t)_{t \in \mathrm{Fin}\,T}$ of families of coalitions in `Finset L`
such that at every time step $t$, $\mathbb{A}_t$ and $\mathbb{U}_t$ are disjoint, $\mathbb{A}_t$
is nonempty and strictly monotone in $t$, $\mathbb{U}_t$ is antitone in $t$, and $\mathbb{A}_t$
is upward-closed under subset inclusion. -/
@[ext]
structure AdditiveAccessStructure (L : Type*) (T : ℕ) where
  /-- Family of authorized coalitions $\mathbb{A}_t$ at time step $t$. -/
  auth : Fin T → Finset (Finset L)
  /-- Family of unauthorized coalitions $\mathbb{U}_t$ at time step $t$. -/
  unauth : Fin T → Finset (Finset L)
  /-- Authorized and unauthorized coalition families are disjoint at every time step $t$. -/
  disjoint : ∀ t : Fin T, Disjoint (auth t) (unauth t)
  /-- At every time step $t$, at least one coalition is authorized. -/
  auth_nonempty : ∀ t : Fin T, (auth t).Nonempty
  /-- The authorized family grows strictly monotonically in $t$. -/
  auth_strictMono : StrictMono auth
  /-- The unauthorized family shrinks monotonically in $t$. -/
  unauth_antitone : Antitone unauth
  /-- Upward closure (monotonicity) of $\mathbb{A}_t$ under subset inclusion. -/
  auth_upward : ∀ (t : Fin T) {A B : Finset L}, A ∈ auth t → A ⊆ B → B ∈ auth t
namespace AdditiveAccessStructure
/-- Extended authorized sequence $\mathbb{A}_0, \mathbb{A}_1, \dots, \mathbb{A}_T$ on
`Fin (T + 1)` with boundary condition $\mathbb{A}_0 = \emptyset$ (`\label{AAS Definition: 1}`). -/
def authWithZero (aas : AdditiveAccessStructure L T) : Fin (T + 1) → Finset (Finset L) :=
  Fin.cases ∅ aas.auth
/-- Definitional unfolding of `AdditiveAccessStructure.authWithZero`. -/
lemma authWithZero_def (aas : AdditiveAccessStructure L T) :
    aas.authWithZero = Fin.cases ∅ aas.auth := rfl
@[simp, grind =] lemma authWithZero_zero (aas : AdditiveAccessStructure L T) :
    aas.authWithZero 0 = ∅ := rfl
@[simp, grind =] lemma authWithZero_succ (aas : AdditiveAccessStructure L T) (t : Fin T) :
    aas.authWithZero t.succ = aas.auth t := Fin.cases_succ t
/-- The boundary-extended authorized sequence
$\mathbb{A}_0 \subset \mathbb{A}_1 \subset \cdots \subset \mathbb{A}_T$
is strictly monotone on `Fin (T + 1)` (`\label{AAS Definition: 1}`). -/
theorem strictMono_authWithZero (aas : AdditiveAccessStructure L T) :
    StrictMono aas.authWithZero := by
  intro i j hij
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact False.elim (lt_irrefl 0 hij)
    | succ t =>
      rw [authWithZero_zero, authWithZero_succ, Finset.empty_ssubset]
      exact aas.auth_nonempty t
  | succ s =>
    induction j using Fin.cases with
    | zero => exact False.elim (Fin.not_lt_zero _ hij)
    | succ t =>
      rw [authWithZero_succ, authWithZero_succ]
      exact aas.auth_strictMono (Fin.succ_lt_succ_iff.mp hij)
/-- Extended unauthorized sequence $\mathbb{U}_0, \mathbb{U}_1, \dots, \mathbb{U}_T$ on
`Fin (T + 1)` with boundary $\mathbb{U}_0 = 2^{\mathcal{L}}$ (`\label{AAS Definition: 2}`). -/
def unauthWithZero [Fintype L] (aas : AdditiveAccessStructure L T) :
    Fin (T + 1) → Finset (Finset L) :=
  Fin.cases Finset.univ aas.unauth
/-- Definitional unfolding of `AdditiveAccessStructure.unauthWithZero`. -/
lemma unauthWithZero_def [Fintype L] (aas : AdditiveAccessStructure L T) :
    aas.unauthWithZero = Fin.cases Finset.univ aas.unauth := rfl
@[simp, grind =] lemma unauthWithZero_zero [Fintype L] (aas : AdditiveAccessStructure L T) :
    aas.unauthWithZero 0 = Finset.univ := rfl
@[simp, grind =] lemma unauthWithZero_succ [Fintype L] (aas : AdditiveAccessStructure L T)
    (t : Fin T) : aas.unauthWithZero t.succ = aas.unauth t := Fin.cases_succ t
/-- The boundary-extended unauthorized sequence
$\mathbb{U}_0 \supseteq \mathbb{U}_1 \supseteq \cdots \supseteq \mathbb{U}_T$
is antitone on `Fin (T + 1)` (`\label{AAS Definition: 2}`). -/
theorem antitone_unauthWithZero [Fintype L] (aas : AdditiveAccessStructure L T) :
    Antitone aas.unauthWithZero := by
  intro i j hij
  induction i using Fin.cases with
  | zero => rw [unauthWithZero_zero]; exact Finset.subset_univ _
  | succ s =>
    induction j using Fin.cases with
    | zero => exact False.elim (not_lt_of_ge hij (Fin.succ_pos s))
    | succ t =>
      rw [unauthWithZero_succ, unauthWithZero_succ]
      exact aas.unauth_antitone (Fin.succ_le_succ_iff.mp hij)
/-- The grand coalition `Finset.univ` is authorized at every time step $t \in \mathrm{Fin}\,T$. -/
theorem univ_mem_auth [Fintype L] (aas : AdditiveAccessStructure L T) (t : Fin T) :
    Finset.univ ∈ aas.auth t := by
  obtain ⟨A, hA⟩ := aas.auth_nonempty t
  exact aas.auth_upward t hA (Finset.subset_univ A)
/-- No authorized coalition at time $t$ belongs to the unauthorized family at time $t$. -/
theorem notMem_unauth_of_mem_auth (aas : AdditiveAccessStructure L T) (t : Fin T)
    {A : Finset L} (hA : A ∈ aas.auth t) : A ∉ aas.unauth t :=
  Finset.disjoint_left.mp (aas.disjoint t) hA
/-- The grand coalition `Finset.univ` is never unauthorized at any time step $t$. -/
theorem univ_notMem_unauth [Fintype L] (aas : AdditiveAccessStructure L T) (t : Fin T) :
    Finset.univ ∉ aas.unauth t :=
  aas.notMem_unauth_of_mem_auth t (aas.univ_mem_auth t)
/-- The cardinality of $\mathbb{A}_t$ strictly increases with $t$. -/
theorem card_lt_card_auth (aas : AdditiveAccessStructure L T) {s t : Fin T} (hst : s < t) :
    (aas.auth s).card < (aas.auth t).card :=
  Finset.card_lt_card (aas.auth_strictMono hst)
/-- At time step $t \in \mathrm{Fin}\,T$, at least $t + 1$ coalitions are authorized:
$t < |\mathbb{A}_t|$. -/
theorem step_lt_card_auth (aas : AdditiveAccessStructure L T) (t : Fin T) :
    t.val < (aas.auth t).card := by
  have hrec : ∀ (k : ℕ) (hk : k < T), k < (aas.auth ⟨k, hk⟩).card := by
    intro k
    induction k with
    | zero => intro hk; exact (aas.auth_nonempty ⟨0, hk⟩).card_pos
    | succ m ih =>
      intro hk
      have hm : m < T := Nat.lt_of_succ_lt hk
      have hlt : (⟨m, hm⟩ : Fin T) < ⟨m + 1, hk⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self m)
      have h1 := ih hm
      have h2 := aas.card_lt_card_auth hlt
      omega
  exact hrec t.val t.isLt
/-- **Finite horizon bound for an Additive Access Structure** (Section I, line 102 of
Miller–Chou, arXiv:2601.09640): since at least one new subset of $\mathcal{L}$ becomes
authorized at each time step and $2^{\mathcal{L}}$ has cardinality $2^{|\mathcal{L}|}$,
the number of time steps satisfies $T \le 2^{|\mathcal{L}|}$. -/
theorem horizon_le_two_pow_card [Fintype L] (aas : AdditiveAccessStructure L T) :
    T ≤ 2 ^ Fintype.card L := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact Nat.zero_le _
  · let tLast : Fin T := ⟨T - 1, Nat.sub_lt hT zero_lt_one⟩
    have hstep : T - 1 < (aas.auth tLast).card := aas.step_lt_card_auth tLast
    have hcard : (aas.auth tLast).card ≤ 2 ^ Fintype.card L := by
      simpa [Fintype.card_finset] using (aas.auth tLast).card_le_univ
    omega
end AdditiveAccessStructure
export AdditiveAccessStructure
  (authWithZero authWithZero_def authWithZero_zero authWithZero_succ strictMono_authWithZero
   unauthWithZero unauthWithZero_def unauthWithZero_zero unauthWithZero_succ
   antitone_unauthWithZero univ_mem_auth notMem_unauth_of_mem_auth univ_notMem_unauth
   card_lt_card_auth step_lt_card_auth horizon_le_two_pow_card)
/-- Concrete 4-participant, 2-step introductory Additive Access Structure example from
Section I (lines 100–102) of Miller–Chou, arXiv:2601.09640 (identifying $\{1, 2, 3, 4\}$
with `Fin 4 = {0, 1, 2, 3}`). -/
def introExampleAAS : AdditiveAccessStructure (Fin 4) 2 where
  auth := ![{{0, 1, 3}, {0, 1, 2, 3}},
    {{0, 1, 3}, {0, 1, 2, 3}} ∪ {{1, 2}, {0, 1, 2}, {1, 2, 3}, {0, 1, 2, 3}}]
  unauth := ![Finset.univ \ {{0, 1, 3}, {0, 1, 2, 3}},
    Finset.univ \ ({{0, 1, 3}, {0, 1, 2, 3}} ∪ {{1, 2}, {0, 1, 2}, {1, 2, 3}, {0, 1, 2, 3}})]
  disjoint := fun t ↦ by fin_cases t <;> exact Finset.disjoint_sdiff
  auth_nonempty := fun t ↦ by fin_cases t <;> exact ⟨{0, 1, 2, 3}, by decide⟩
  auth_strictMono := fun s t hst ↦ by
    fin_cases s <;> fin_cases t
    · exact False.elim (lt_irrefl _ hst)
    · decide
    · exact False.elim (not_lt_of_ge (by decide) hst)
    · exact False.elim (lt_irrefl _ hst)
  unauth_antitone := fun s t hst ↦ by
    fin_cases s <;> fin_cases t
    · exact Finset.Subset.rfl
    · decide
    · exact False.elim (not_le_of_gt (by decide) hst)
    · exact Finset.Subset.rfl
  auth_upward := fun t {A B} hA hAB ↦ by revert A B; fin_cases t <;> decide
@[simp, grind =] lemma introExampleAAS_auth_zero :
    introExampleAAS.auth 0 = {{0, 1, 3}, {0, 1, 2, 3}} := rfl
@[simp, grind =] lemma introExampleAAS_auth_one :
    introExampleAAS.auth 1 =
      {{0, 1, 3}, {0, 1, 2, 3}} ∪ {{1, 2}, {0, 1, 2}, {1, 2, 3}, {0, 1, 2, 3}} := rfl
@[simp, grind =] lemma introExampleAAS_unauth_zero :
    introExampleAAS.unauth 0 = Finset.univ \ {{0, 1, 3}, {0, 1, 2, 3}} := rfl
@[simp, grind =] lemma introExampleAAS_unauth_one :
    introExampleAAS.unauth 1 =
      Finset.univ \ ({{0, 1, 3}, {0, 1, 2, 3}} ∪
        {{1, 2}, {0, 1, 2}, {1, 2, 3}, {0, 1, 2, 3}}) := rfl
/-- At both time steps $t \in \mathrm{Fin}\,2$ of `introExampleAAS`, the unauthorized family is
nonempty (e.g. $\emptyset \in \mathbb{U}_t$). -/
theorem introExampleAAS_unauth_nonempty (t : Fin 2) :
    (introExampleAAS.unauth t).Nonempty := by
  fin_cases t <;> exact ⟨∅, by decide⟩
end AdditiveAccessStructure
/-! ### 3. Threshold Additive Access Structures (Definition 4) -/
section ThresholdFamilies
variable {L : Type*} [Fintype L]
/-- Cardinality-threshold authorized family
$\{\mathcal{A} \subseteq \mathcal{L} : |\mathcal{A}| \ge u\}$. -/
def thresholdAuth (u : ℕ) : Finset (Finset L) :=
  Finset.univ.filter (fun A : Finset L ↦ u ≤ A.card)
/-- Definitional unfolding of `thresholdAuth`. -/
lemma thresholdAuth_def (u : ℕ) :
    thresholdAuth (L := L) u = Finset.univ.filter (fun A : Finset L ↦ u ≤ A.card) := rfl
/-- Cardinality-threshold unauthorized family
$\{\mathcal{U} \subseteq \mathcal{L} : |\mathcal{U}| \le v\}$. -/
def thresholdUnauth (v : ℕ) : Finset (Finset L) :=
  Finset.univ.filter (fun U : Finset L ↦ U.card ≤ v)
/-- Definitional unfolding of `thresholdUnauth`. -/
lemma thresholdUnauth_def (v : ℕ) :
    thresholdUnauth (L := L) v = Finset.univ.filter (fun U : Finset L ↦ U.card ≤ v) := rfl
@[simp, grind =] lemma mem_thresholdAuth_iff {u : ℕ} {A : Finset L} :
    A ∈ thresholdAuth u ↔ u ≤ A.card := by simp [thresholdAuth_def]
@[simp, grind =] lemma mem_thresholdUnauth_iff {v : ℕ} {U : Finset L} :
    U ∈ thresholdUnauth v ↔ U.card ≤ v := by simp [thresholdUnauth_def]
/-- `thresholdAuth u` is nonempty if and only if $u \le |\mathcal{L}|$. -/
@[simp, grind =] theorem thresholdAuth_nonempty_iff (u : ℕ) :
    (thresholdAuth (L := L) u).Nonempty ↔ u ≤ Fintype.card L := by
  refine ⟨fun ⟨A, hA⟩ ↦ (mem_thresholdAuth_iff.mp hA).trans A.card_le_univ, fun hu ↦ ?_⟩
  exact ⟨Finset.univ, mem_thresholdAuth_iff.mpr (by simpa using hu)⟩
/-- `thresholdUnauth v` is always nonempty since $\emptyset \in \mathrm{thresholdUnauth}(v)$. -/
theorem thresholdUnauth_nonempty (v : ℕ) : (thresholdUnauth (L := L) v).Nonempty :=
  ⟨∅, by simp⟩
/-- For $u \le |\mathcal{L}|$, `thresholdAuth u` and `thresholdUnauth v` are disjoint if and only
if $v < u$. -/
theorem disjoint_thresholdAuth_thresholdUnauth_iff {u v : ℕ} (hu : u ≤ Fintype.card L) :
    Disjoint (thresholdAuth (L := L) u) (thresholdUnauth v) ↔ v < u := by
  rw [Finset.disjoint_left]
  simp only [mem_thresholdAuth_iff, mem_thresholdUnauth_iff, not_le]
  refine ⟨fun h ↦ ?_, fun hvu A hA ↦ lt_of_lt_of_le hvu hA⟩
  obtain ⟨A, _, hcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset L))
    (by simpa using hu)
  exact hcard ▸ h hcard.symm.le
/-- For $u_1 \le |\mathcal{L}|$, `thresholdAuth u₁ ⊂ thresholdAuth u₂` iff $u_2 < u_1$. -/
theorem thresholdAuth_ssubset_thresholdAuth_iff {u₁ u₂ : ℕ} (hu₁ : u₁ ≤ Fintype.card L) :
    thresholdAuth (L := L) u₁ ⊂ thresholdAuth u₂ ↔ u₂ < u₁ := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun ⟨hsub, hne⟩ ↦ ?_, fun hlt ↦ ⟨fun A hA ↦ ?_, fun heq ↦ ?_⟩⟩
  · by_contra! hle
    apply hne
    ext A
    simp only [mem_thresholdAuth_iff]
    exact ⟨fun h ↦ mem_thresholdAuth_iff.mp (hsub (mem_thresholdAuth_iff.mpr h)),
      fun h ↦ hle.trans h⟩
  · exact mem_thresholdAuth_iff.mpr (hlt.le.trans (mem_thresholdAuth_iff.mp hA))
  · obtain ⟨A, _, hcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset L))
      (by simpa using hlt.le.trans hu₁)
    have hmem2 : A ∈ thresholdAuth u₂ := mem_thresholdAuth_iff.mpr hcard.symm.le
    rw [← heq, mem_thresholdAuth_iff] at hmem2
    omega
/-- For $v_1 \le |\mathcal{L}|$, `thresholdUnauth v₁ ⊆ thresholdUnauth v₂` iff $v_1 \le v_2$. -/
theorem thresholdUnauth_subset_thresholdUnauth_iff {v₁ v₂ : ℕ} (hv₁ : v₁ ≤ Fintype.card L) :
    thresholdUnauth (L := L) v₁ ⊆ thresholdUnauth v₂ ↔ v₁ ≤ v₂ := by
  refine ⟨fun hsub ↦ ?_, fun hle U hU ↦
    mem_thresholdUnauth_iff.mpr ((mem_thresholdUnauth_iff.mp hU).trans hle)⟩
  obtain ⟨U, _, hcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset L))
    (by simpa using hv₁)
  exact hcard ▸ mem_thresholdUnauth_iff.mp (hsub (mem_thresholdUnauth_iff.mpr hcard.le))
end ThresholdFamilies
/-- **Threshold Additive Access Structure (TAAS)** (`\label{Threshold AAS}`, Definition 4 of
Miller–Chou, arXiv:2601.09640): an Additive Access Structure parameterized by functions
$f_1, f_2 : \mathrm{Fin}\,T \to [0, |\mathcal{L}|]$ such that
$\mathbb{A}_t = \{\mathcal{A} \subseteq \mathcal{L} : |\mathcal{A}| \ge f_1(t)\}$ and
$\mathbb{U}_t = \{\mathcal{U} \subseteq \mathcal{L} : |\mathcal{U}| \le f_2(t)\}$ at every
time step $t$. -/
structure ThresholdAAS (L : Type*) [Fintype L] (T : ℕ) extends AdditiveAccessStructure L T where
  /-- Authorization cardinality threshold $f_1(t) \in [0, |\mathcal{L}|]$ at time step $t$. -/
  f₁ : Fin T → ℕ
  /-- Unauthorized cardinality threshold $f_2(t) \in [0, |\mathcal{L}|]$ at time step $t$. -/
  f₂ : Fin T → ℕ
  /-- The authorization threshold $f_1(t)$ never exceeds $|\mathcal{L}|$. -/
  f₁_le_card : ∀ t : Fin T, f₁ t ≤ Fintype.card L
  /-- The unauthorized threshold $f_2(t)$ never exceeds $|\mathcal{L}|$. -/
  f₂_le_card : ∀ t : Fin T, f₂ t ≤ Fintype.card L
  /-- At each time step $t$, $\mathbb{A}_t = \{\mathcal{A} : |\mathcal{A}| \ge f_1(t)\}$. -/
  auth_eq : ∀ t : Fin T, auth t = thresholdAuth (f₁ t)
  /-- At each time step $t$, $\mathbb{U}_t = \{\mathcal{U} : |\mathcal{U}| \le f_2(t)\}$. -/
  unauth_eq : ∀ t : Fin T, unauth t = thresholdUnauth (f₂ t)
namespace ThresholdAAS
section ThresholdProps
variable {L : Type*} [Fintype L] {T : ℕ}
/-- At every time step $t$, the unauthorized threshold is strictly smaller than the authorization
threshold: $f_2(t) < f_1(t)$. -/
theorem f₂_lt_f₁ (taas : ThresholdAAS L T) (t : Fin T) : taas.f₂ t < taas.f₁ t := by
  have hdisj := taas.disjoint t
  rw [taas.auth_eq t, taas.unauth_eq t,
    disjoint_thresholdAuth_thresholdUnauth_iff (taas.f₁_le_card t)] at hdisj
  exact hdisj
/-- The authorization threshold $f_1$ is strictly antitone ($s < t \Rightarrow f_1(t) < f_1(s)$). -/
theorem strictAnti_f₁ (taas : ThresholdAAS L T) : StrictAnti taas.f₁ := by
  intro s t hst
  have hmono := taas.auth_strictMono hst
  rw [taas.auth_eq s, taas.auth_eq t,
    thresholdAuth_ssubset_thresholdAuth_iff (taas.f₁_le_card s)] at hmono
  exact hmono
/-- The unauthorized threshold $f_2$ is antitone ($s \le t \Rightarrow f_2(t) \le f_2(s)$). -/
theorem antitone_f₂ (taas : ThresholdAAS L T) : Antitone taas.f₂ := by
  intro s t hst
  have hanti := taas.unauth_antitone hst
  rw [taas.unauth_eq s, taas.unauth_eq t,
    thresholdUnauth_subset_thresholdUnauth_iff (taas.f₂_le_card t)] at hanti
  exact hanti
/-- At every time step $t$, the unauthorized coalition family of a `ThresholdAAS` is nonempty. -/
theorem unauth_nonempty (taas : ThresholdAAS L T) (t : Fin T) :
    (taas.unauth t).Nonempty := by
  rw [taas.unauth_eq t]; exact thresholdUnauth_nonempty (taas.f₂ t)
/-- Construct a `ThresholdAAS L T` from threshold profiles
$f_1, f_2 : \mathrm{Fin}\,T \to \mathbb{N}$ satisfying $f_1(t) \le |\mathcal{L}|$,
$f_2(t) < f_1(t)$, `StrictAnti f₁`, and `Antitone f₂`. -/
def mkOfThresholds (f₁ f₂ : Fin T → ℕ)
    (hf₁_le : ∀ t : Fin T, f₁ t ≤ Fintype.card L)
    (hf₂_lt : ∀ t : Fin T, f₂ t < f₁ t)
    (hf₁_anti : StrictAnti f₁) (hf₂_anti : Antitone f₂) : ThresholdAAS L T where
  auth := fun t ↦ thresholdAuth (f₁ t)
  unauth := fun t ↦ thresholdUnauth (f₂ t)
  disjoint := fun t ↦
    (disjoint_thresholdAuth_thresholdUnauth_iff (hf₁_le t)).mpr (hf₂_lt t)
  auth_nonempty := fun t ↦ (thresholdAuth_nonempty_iff (f₁ t)).mpr (hf₁_le t)
  auth_strictMono := fun s _ hst ↦
    (thresholdAuth_ssubset_thresholdAuth_iff (hf₁_le s)).mpr (hf₁_anti hst)
  unauth_antitone := fun _ t hst ↦
    (thresholdUnauth_subset_thresholdUnauth_iff ((hf₂_lt t).le.trans (hf₁_le t))).mpr
      (hf₂_anti hst)
  auth_upward := fun _ {_ _} hA hAB ↦
    mem_thresholdAuth_iff.mpr ((mem_thresholdAuth_iff.mp hA).trans (Finset.card_le_card hAB))
  f₁ := f₁
  f₂ := f₂
  f₁_le_card := hf₁_le
  f₂_le_card := fun t ↦ (hf₂_lt t).le.trans (hf₁_le t)
  auth_eq := fun _ ↦ rfl
  unauth_eq := fun _ ↦ rfl
@[simp, grind =] lemma mkOfThresholds_f₁ (f₁ f₂ : Fin T → ℕ)
    (hf₁_le : ∀ t : Fin T, f₁ t ≤ Fintype.card L) (hf₂_lt : ∀ t : Fin T, f₂ t < f₁ t)
    (hf₁_anti : StrictAnti f₁) (hf₂_anti : Antitone f₂) :
    (mkOfThresholds (L := L) f₁ f₂ hf₁_le hf₂_lt hf₁_anti hf₂_anti).f₁ = f₁ := rfl
@[simp, grind =] lemma mkOfThresholds_f₂ (f₁ f₂ : Fin T → ℕ)
    (hf₁_le : ∀ t : Fin T, f₁ t ≤ Fintype.card L) (hf₂_lt : ∀ t : Fin T, f₂ t < f₁ t)
    (hf₁_anti : StrictAnti f₁) (hf₂_anti : Antitone f₂) :
    (mkOfThresholds (L := L) f₁ f₂ hf₁_le hf₂_lt hf₁_anti hf₂_anti).f₂ = f₂ := rfl
@[simp, grind =] lemma mkOfThresholds_auth (f₁ f₂ : Fin T → ℕ)
    (hf₁_le : ∀ t : Fin T, f₁ t ≤ Fintype.card L) (hf₂_lt : ∀ t : Fin T, f₂ t < f₁ t)
    (hf₁_anti : StrictAnti f₁) (hf₂_anti : Antitone f₂) (t : Fin T) :
    (mkOfThresholds (L := L) f₁ f₂ hf₁_le hf₂_lt hf₁_anti hf₂_anti).auth t =
      thresholdAuth (f₁ t) := rfl
@[simp, grind =] lemma mkOfThresholds_unauth (f₁ f₂ : Fin T → ℕ)
    (hf₁_le : ∀ t : Fin T, f₁ t ≤ Fintype.card L) (hf₂_lt : ∀ t : Fin T, f₂ t < f₁ t)
    (hf₁_anti : StrictAnti f₁) (hf₂_anti : Antitone f₂) (t : Fin T) :
    (mkOfThresholds (L := L) f₁ f₂ hf₁_le hf₂_lt hf₁_anti hf₂_anti).unauth t =
      thresholdUnauth (f₂ t) := rfl
end ThresholdProps
end ThresholdAAS
/-! ### 4. Discrete Memoryless Source (DMS) Projections and Single-Letter Entropies -/
section DiscreteMemorylessSource
variable {L Y : Type*} {X : L → Type*}
/-- Single-letter dealer observation random variable
$Y : \mathcal{Y} \times \mathcal{X}_{\mathcal{L}} \to \mathcal{Y}$. -/
def dmsDealerRV : (Y × (∀ l : L, X l)) → Y := Prod.fst
/-- Definitional unfolding of `dmsDealerRV`. -/
lemma dmsDealerRV_def : (dmsDealerRV : (Y × (∀ l : L, X l)) → Y) = Prod.fst := rfl
@[simp, grind =] lemma dmsDealerRV_apply (ω : Y × (∀ l : L, X l)) : dmsDealerRV ω = ω.1 := rfl
/-- `dmsDealerRV` is measurable on any product measurable space. -/
@[fun_prop] theorem measurable_dmsDealerRV [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)] :
    Measurable (dmsDealerRV : (Y × (∀ l : L, X l)) → Y) := measurable_fst
/-- Single-letter coalition observation random variable
$X_S : \mathcal{Y} \times \mathcal{X}_{\mathcal{L}} \to \prod_{l \in S} \mathcal{X}_l$
for a coalition $S \subseteq \mathcal{L}$. -/
def dmsCoalitionRV (S : Finset L) : (Y × (∀ l : L, X l)) → (∀ l : S, X l.1) :=
  fun ω l ↦ ω.2 l.1
/-- Definitional unfolding of `dmsCoalitionRV`. -/
lemma dmsCoalitionRV_def (S : Finset L) :
    (dmsCoalitionRV S : (Y × (∀ l : L, X l)) → (∀ l : S, X l.1)) = fun ω l ↦ ω.2 l.1 := rfl
@[simp, grind =] lemma dmsCoalitionRV_apply (S : Finset L) (ω : Y × (∀ l : L, X l)) (l : S) :
    dmsCoalitionRV S ω l = ω.2 l.1 := rfl
/-- `dmsCoalitionRV S` is measurable on any product measurable space. -/
@[fun_prop] theorem measurable_dmsCoalitionRV
    [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)] (S : Finset L) :
    Measurable (dmsCoalitionRV S : (Y × (∀ l : L, X l)) → (∀ l : S, X l.1)) := by
  unfold dmsCoalitionRV; fun_prop
/-- $n$-letter i.i.d. Discrete Memoryless Source block law $p^{\otimes n}$ on
$\mathrm{Fin}\,n \to (\mathcal{Y} \times \mathcal{X}_{\mathcal{L}})$. -/
def dmsBlockPMF (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) :
    PMF (Fin n → (Y × (∀ l : L, X l))) :=
  PMF.pi (fun _ : Fin n ↦ p)
/-- Definitional unfolding of `dmsBlockPMF`. -/
lemma dmsBlockPMF_def (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) :
    dmsBlockPMF p n = PMF.pi (fun _ : Fin n ↦ p) := rfl
@[simp, grind =] lemma dmsBlockPMF_apply (p : PMF (Y × (∀ l : L, X l))) (n : ℕ)
    (ω : Fin n → (Y × (∀ l : L, X l))) :
    dmsBlockPMF p n ω = ∏ i : Fin n, p (ω i) := rfl
/-- $n$-block dealer observation random variable
$Y^n : (\mathcal{Y} \times \mathcal{X}_{\mathcal{L}})^n \to \mathcal{Y}^n$. -/
def dmsBlockDealerRV (n : ℕ) : (Fin n → (Y × (∀ l : L, X l))) → (Fin n → Y) :=
  fun ω i ↦ (ω i).1
/-- Definitional unfolding of `dmsBlockDealerRV`. -/
lemma dmsBlockDealerRV_def (n : ℕ) :
    (dmsBlockDealerRV n : (Fin n → (Y × (∀ l : L, X l))) → (Fin n → Y)) =
      fun ω i ↦ (ω i).1 := rfl
@[simp, grind =] lemma dmsBlockDealerRV_apply (n : ℕ)
    (ω : Fin n → (Y × (∀ l : L, X l))) (i : Fin n) :
    dmsBlockDealerRV n ω i = (ω i).1 := rfl
/-- `dmsBlockDealerRV n` is measurable on any product measurable space. -/
@[fun_prop] theorem measurable_dmsBlockDealerRV
    [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)] (n : ℕ) :
    Measurable (dmsBlockDealerRV n : (Fin n → (Y × (∀ l : L, X l))) → (Fin n → Y)) := by
  unfold dmsBlockDealerRV; fun_prop
/-- $n$-block coalition observation random variable
$X_S^n : (\mathcal{Y} \times \mathcal{X}_{\mathcal{L}})^n \to (\prod_{l \in S} \mathcal{X}_l)^n$
for a coalition $S \subseteq \mathcal{L}$. -/
def dmsBlockCoalitionRV (n : ℕ) (S : Finset L) :
    (Fin n → (Y × (∀ l : L, X l))) → (Fin n → ∀ l : S, X l.1) :=
  fun ω i l ↦ (ω i).2 l.1
/-- Definitional unfolding of `dmsBlockCoalitionRV`. -/
lemma dmsBlockCoalitionRV_def (n : ℕ) (S : Finset L) :
    (dmsBlockCoalitionRV n S : (Fin n → (Y × (∀ l : L, X l))) → (Fin n → ∀ l : S, X l.1)) =
      fun ω i l ↦ (ω i).2 l.1 := rfl
@[simp, grind =] lemma dmsBlockCoalitionRV_apply (n : ℕ) (S : Finset L)
    (ω : Fin n → (Y × (∀ l : L, X l))) (i : Fin n) (l : S) :
    dmsBlockCoalitionRV n S ω i l = (ω i).2 l.1 := rfl
/-- `dmsBlockCoalitionRV n S` is measurable on any product measurable space. -/
@[fun_prop] theorem measurable_dmsBlockCoalitionRV
    [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)] (n : ℕ) (S : Finset L) :
    Measurable
      (dmsBlockCoalitionRV n S : (Fin n → (Y × (∀ l : L, X l))) → (Fin n → ∀ l : S, X l.1)) := by
  unfold dmsBlockCoalitionRV; fun_prop
/-- Single-letter conditional Shannon entropy $H(Y \mid X_S)$ of the dealer's observation $Y$
given coalition $S$'s joint observation $X_S$ under $p_{Y X_{\mathcal{L}}}$. -/
def dmsCondEntropy [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (S : Finset L) : ℝ :=
  by classical exact condEntropyRVReal dmsDealerRV (dmsCoalitionRV S) p.toMeasure
/-- Definitional unfolding of `dmsCondEntropy`. -/
lemma dmsCondEntropy_def [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (S : Finset L) :
    dmsCondEntropy p S =
      by classical exact condEntropyRVReal dmsDealerRV (dmsCoalitionRV S) p.toMeasure := rfl
/-- Single-letter conditional mutual information $I(Y; X_A \mid X_U)$ between the dealer's
observation $Y$ and authorized coalition $A$'s observation $X_A$ given unauthorized coalition
$U$'s observation $X_U$ under $p_{Y X_{\mathcal{L}}}$. -/
def dmsCondMutualInfo [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (A U : Finset L) : ℝ :=
  by classical exact
    condMutualInfoRVReal dmsDealerRV (dmsCoalitionRV A) (dmsCoalitionRV U) p.toMeasure
/-- Definitional unfolding of `dmsCondMutualInfo`. -/
lemma dmsCondMutualInfo_def [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (A U : Finset L) :
    dmsCondMutualInfo p A U =
      by classical exact
        condMutualInfoRVReal dmsDealerRV (dmsCoalitionRV A) (dmsCoalitionRV U) p.toMeasure := rfl
end DiscreteMemorylessSource
/-! ### 5. Secret Sharing Strategies and Achievable Rate Tuples (Definitions 2 and 3) -/
section SecretSharingStrategy
variable {L : Type*} {T : ℕ} {Y : Type*} {X : L → Type*} {n : ℕ}
/-- **Secret Sharing Strategy for an Additive Access Structure** (Definition 2 of
Miller–Chou, arXiv:2601.09640) at blocklength $n$:
- key alphabet $\mathcal{S}_t = \mathrm{Fin}(\mathrm{keyCard}\,t)$ of positive cardinality at each
  time step $t \in \mathrm{Fin}\,T$;
- message alphabet $\mathcal{M}_t = \mathrm{Fin}(\mathrm{msgCard}\,t)$ of positive cardinality at
  each time step $t \in \mathrm{Fin}\,T$;
- secret encoding map $e_t$ producing $S_t \in \mathcal{S}_t$ from
  $(Y^n, \mathbb{A}_t, \mathbb{U}_t, S^{t-1}, M^{t-1})$;
- public message encoding map $f_t$ producing $M_t \in \mathcal{M}_t$ from
  $(Y^n, \mathbb{A}_t, \mathbb{U}_t, S^t, M^{t-1})$;
- coalition decoding map $d_t(\mathcal{A})$ producing $\hat{S}_t \in \mathrm{Option}\,\mathcal{S}_t$
  from $(X_{\mathcal{A}}^n, M^t)$. -/
structure AASStrategy (L : Type*) (T : ℕ) (Y : Type*) (X : L → Type*) (n : ℕ) where
  /-- Key alphabet cardinality $|\mathcal{S}_t|$ at time step $t$. -/
  keyCard : Fin T → ℕ
  /-- Public message alphabet cardinality $|\mathcal{M}_t|$ at time step $t$. -/
  msgCard : Fin T → ℕ
  /-- Every key alphabet $\mathcal{S}_t$ is nonempty ($|\mathcal{S}_t| > 0$). -/
  keyCard_pos : ∀ t : Fin T, 0 < keyCard t
  /-- Every public message alphabet $\mathcal{M}_t$ is nonempty ($|\mathcal{M}_t| > 0$). -/
  msgCard_pos : ∀ t : Fin T, 0 < msgCard t
  /-- Secret encoder $e_t(Y^n, \mathbb{A}_t, \mathbb{U}_t, S^{t-1}, M^{t-1}) \in \mathcal{S}_t$. -/
  encodeSecret : ∀ t : Fin T, (Fin n → Y) → Finset (Finset L) → Finset (Finset L) →
    (∀ i : {i : Fin T // i < t}, Fin (keyCard i.1)) →
    (∀ i : {i : Fin T // i < t}, Fin (msgCard i.1)) → Fin (keyCard t)
  /-- Message encoder $f_t(Y^n, \mathbb{A}_t, \mathbb{U}_t, S^t, M^{t-1}) \in \mathcal{M}_t$. -/
  encodeMsg : ∀ t : Fin T, (Fin n → Y) → Finset (Finset L) → Finset (Finset L) →
    (∀ i : {i : Fin T // i ≤ t}, Fin (keyCard i.1)) →
    (∀ i : {i : Fin T // i < t}, Fin (msgCard i.1)) → Fin (msgCard t)
  /-- Coalition decoder $d_t(\mathcal{A})(X_{\mathcal{A}}^n, M^t)$. -/
  decode : ∀ (t : Fin T) (A : Finset L), (Fin n → ∀ l : A, X l.1) →
    (∀ i : {i : Fin T // i ≤ t}, Fin (msgCard i.1)) → Option (Fin (keyCard t))
namespace AASStrategy
/-- Simultaneous recursive evaluation of `(S_t, M_t)` at step `t : Fin T` by well-founded
recursion on `t`. -/
def dealerStep (strat : AASStrategy L T Y X n) (aas : AdditiveAccessStructure L T)
    (y : Fin n → Y) : ∀ t : Fin T, Fin (strat.keyCard t) × Fin (strat.msgCard t) :=
  (measure (fun t : Fin T ↦ t.val)).wf.fix fun t rec ↦
    let sPrev : ∀ i : {i : Fin T // i < t}, Fin (strat.keyCard i.1) :=
      fun i ↦ (rec i.1 i.2).1
    let mPrev : ∀ i : {i : Fin T // i < t}, Fin (strat.msgCard i.1) :=
      fun i ↦ (rec i.1 i.2).2
    let st : Fin (strat.keyCard t) :=
      strat.encodeSecret t y (aas.auth t) (aas.unauth t) sPrev mPrev
    let sCurr : ∀ i : {i : Fin T // i ≤ t}, Fin (strat.keyCard i.1) :=
      fun i ↦ if h : i.1 = t then ⟨st.val, h.symm ▸ st.isLt⟩
        else (rec i.1 (lt_of_le_of_ne i.2 h)).1
    let mt : Fin (strat.msgCard t) :=
      strat.encodeMsg t y (aas.auth t) (aas.unauth t) sCurr mPrev
    (st, mt)
/-- Step-$t$ secret $S_t = e_t(y^n, \mathbb{A}_t, \mathbb{U}_t, S^{t-1}, M^{t-1})$ computed by
the dealer (Definition 2, step 2). -/
def dealerSecret (strat : AASStrategy L T Y X n) (aas : AdditiveAccessStructure L T)
    (y : Fin n → Y) (t : Fin T) : Fin (strat.keyCard t) :=
  (strat.dealerStep aas y t).1
/-- Step-$t$ public message $M_t = f_t(y^n, \mathbb{A}_t, \mathbb{U}_t, S^t, M^{t-1})$ sent by
the dealer (Definition 2, step 3). -/
def dealerMsg (strat : AASStrategy L T Y X n) (aas : AdditiveAccessStructure L T)
    (y : Fin n → Y) (t : Fin T) : Fin (strat.msgCard t) :=
  (strat.dealerStep aas y t).2
/-- Recursive unfolding equation for `dealerSecret`:
$S_t = e_t(y^n, \mathbb{A}_t, \mathbb{U}_t, (S_i)_{i < t}, (M_i)_{i < t})$. -/
theorem dealerSecret_eq (strat : AASStrategy L T Y X n) (aas : AdditiveAccessStructure L T)
    (y : Fin n → Y) (t : Fin T) :
    strat.dealerSecret aas y t =
      strat.encodeSecret t y (aas.auth t) (aas.unauth t)
        (fun i ↦ strat.dealerSecret aas y i.1)
        (fun i ↦ strat.dealerMsg aas y i.1) := by
  dsimp only [dealerSecret, dealerMsg, dealerStep]
  rw [WellFounded.fix_eq]
/-- Recursive unfolding equation for `dealerMsg`:
$M_t = f_t(y^n, \mathbb{A}_t, \mathbb{U}_t, (S_i)_{i \le t}, (M_i)_{i < t})$. -/
theorem dealerMsg_eq (strat : AASStrategy L T Y X n) (aas : AdditiveAccessStructure L T)
    (y : Fin n → Y) (t : Fin T) :
    strat.dealerMsg aas y t =
      strat.encodeMsg t y (aas.auth t) (aas.unauth t)
        (fun i ↦ strat.dealerSecret aas y i.1)
        (fun i ↦ strat.dealerMsg aas y i.1) := by
  have hsec := strat.dealerSecret_eq aas y t
  conv_lhs => unfold dealerMsg dealerStep; rw [WellFounded.fix_eq]
  dsimp only
  congr 1
  funext i
  split_ifs with h
  · apply Fin.ext
    change (strat.encodeSecret t y (aas.auth t) (aas.unauth t)
      (fun j ↦ strat.dealerSecret aas y j.1)
      (fun j ↦ strat.dealerMsg aas y j.1)).val = (strat.dealerSecret aas y i.1).val
    rw [← hsec, h]
  · rfl
/-- Construct an `AASStrategy` whose secret and message encoders at time $t$ depend directly on
$(Y^n, \mathbb{A}_t, \mathbb{U}_t)$. -/
def ofDirectEncoding (keyCard msgCard : Fin T → ℕ)
    (keyCard_pos : ∀ t : Fin T, 0 < keyCard t)
    (msgCard_pos : ∀ t : Fin T, 0 < msgCard t)
    (directSecret : ∀ t : Fin T, (Fin n → Y) → Finset (Finset L) → Finset (Finset L) →
      Fin (keyCard t))
    (directMsg : ∀ t : Fin T, (Fin n → Y) → Finset (Finset L) → Finset (Finset L) →
      Fin (msgCard t))
    (decode : ∀ (t : Fin T) (A : Finset L), (Fin n → ∀ l : A, X l.1) →
      (∀ i : {i : Fin T // i ≤ t}, Fin (msgCard i.1)) → Option (Fin (keyCard t))) :
    AASStrategy L T Y X n where
  keyCard := keyCard
  msgCard := msgCard
  keyCard_pos := keyCard_pos
  msgCard_pos := msgCard_pos
  encodeSecret := fun t y A U _ _ ↦ directSecret t y A U
  encodeMsg := fun t y A U _ _ ↦ directMsg t y A U
  decode := decode
@[simp, grind =] theorem dealerSecret_ofDirectEncoding (keyCard msgCard : Fin T → ℕ)
    (keyCard_pos : ∀ t : Fin T, 0 < keyCard t) (msgCard_pos : ∀ t : Fin T, 0 < msgCard t)
    (directSecret : ∀ t : Fin T, (Fin n → Y) → Finset (Finset L) → Finset (Finset L) →
      Fin (keyCard t))
    (directMsg : ∀ t : Fin T, (Fin n → Y) → Finset (Finset L) → Finset (Finset L) →
      Fin (msgCard t))
    (decode : ∀ (t : Fin T) (A : Finset L), (Fin n → ∀ l : A, X l.1) →
      (∀ i : {i : Fin T // i ≤ t}, Fin (msgCard i.1)) → Option (Fin (keyCard t)))
    (aas : AdditiveAccessStructure L T) (y : Fin n → Y) (t : Fin T) :
    (ofDirectEncoding keyCard msgCard keyCard_pos msgCard_pos directSecret directMsg
      decode).dealerSecret aas y t = directSecret t y (aas.auth t) (aas.unauth t) := by
  rw [dealerSecret_eq]; rfl
@[simp, grind =] theorem dealerMsg_ofDirectEncoding (keyCard msgCard : Fin T → ℕ)
    (keyCard_pos : ∀ t : Fin T, 0 < keyCard t) (msgCard_pos : ∀ t : Fin T, 0 < msgCard t)
    (directSecret : ∀ t : Fin T, (Fin n → Y) → Finset (Finset L) → Finset (Finset L) →
      Fin (keyCard t))
    (directMsg : ∀ t : Fin T, (Fin n → Y) → Finset (Finset L) → Finset (Finset L) →
      Fin (msgCard t))
    (decode : ∀ (t : Fin T) (A : Finset L), (Fin n → ∀ l : A, X l.1) →
      (∀ i : {i : Fin T // i ≤ t}, Fin (msgCard i.1)) → Option (Fin (keyCard t)))
    (aas : AdditiveAccessStructure L T) (y : Fin n → Y) (t : Fin T) :
    (ofDirectEncoding keyCard msgCard keyCard_pos msgCard_pos directSecret directMsg
      decode).dealerMsg aas y t = directMsg t y (aas.auth t) (aas.unauth t) := by
  rw [dealerMsg_eq]; rfl
/-- Induced step-$t$ dealer secret random variable $S_t(\omega)$ on the $n$-block sample space. -/
def secretRV (strat : AASStrategy L T Y X n) (aas : AdditiveAccessStructure L T)
    (t : Fin T) (ω : Fin n → (Y × (∀ l : L, X l))) : Fin (strat.keyCard t) :=
  strat.dealerSecret aas (dmsBlockDealerRV n ω) t
/-- Definitional unfolding of `AASStrategy.secretRV`. -/
lemma secretRV_def (strat : AASStrategy L T Y X n) (aas : AdditiveAccessStructure L T)
    (t : Fin T) :
    strat.secretRV aas t = fun ω ↦ strat.dealerSecret aas (dmsBlockDealerRV n ω) t := rfl
@[simp, grind =] lemma secretRV_apply (strat : AASStrategy L T Y X n)
    (aas : AdditiveAccessStructure L T) (t : Fin T) (ω : Fin n → (Y × (∀ l : L, X l))) :
    strat.secretRV aas t ω = strat.dealerSecret aas (dmsBlockDealerRV n ω) t := rfl
/-- Induced step-$t$ public message random variable $M_t(\omega)$ on the $n$-block sample space. -/
def msgRV (strat : AASStrategy L T Y X n) (aas : AdditiveAccessStructure L T)
    (t : Fin T) (ω : Fin n → (Y × (∀ l : L, X l))) : Fin (strat.msgCard t) :=
  strat.dealerMsg aas (dmsBlockDealerRV n ω) t
/-- Definitional unfolding of `AASStrategy.msgRV`. -/
lemma msgRV_def (strat : AASStrategy L T Y X n) (aas : AdditiveAccessStructure L T)
    (t : Fin T) :
    strat.msgRV aas t = fun ω ↦ strat.dealerMsg aas (dmsBlockDealerRV n ω) t := rfl
@[simp, grind =] lemma msgRV_apply (strat : AASStrategy L T Y X n)
    (aas : AdditiveAccessStructure L T) (t : Fin T) (ω : Fin n → (Y × (∀ l : L, X l))) :
    strat.msgRV aas t ω = strat.dealerMsg aas (dmsBlockDealerRV n ω) t := rfl
/-- Cumulative public message transcript random variable $M^t(\omega) = (M_i(\omega))_{i \le t}$. -/
def msgHistoryRV (strat : AASStrategy L T Y X n) (aas : AdditiveAccessStructure L T)
    (t : Fin T) (ω : Fin n → (Y × (∀ l : L, X l))) :
    ∀ i : {i : Fin T // i ≤ t}, Fin (strat.msgCard i.1) :=
  fun i ↦ strat.msgRV aas i.1 ω
/-- Definitional unfolding of `AASStrategy.msgHistoryRV`. -/
lemma msgHistoryRV_def (strat : AASStrategy L T Y X n) (aas : AdditiveAccessStructure L T)
    (t : Fin T) :
    strat.msgHistoryRV aas t =
      fun ω (i : {i : Fin T // i ≤ t}) ↦ strat.msgRV aas i.1 ω := rfl
@[simp, grind =] lemma msgHistoryRV_apply (strat : AASStrategy L T Y X n)
    (aas : AdditiveAccessStructure L T) (t : Fin T) (ω : Fin n → (Y × (∀ l : L, X l)))
    (i : {i : Fin T // i ≤ t}) :
    strat.msgHistoryRV aas t ω i = strat.msgRV aas i.1 ω := rfl
/-- Decoded secret estimate
$\hat{S}_t(\mathcal{A})(\omega) = d_t(\mathcal{A})(X_{\mathcal{A}}^n(\omega), M^t(\omega))$
computed by coalition $\mathcal{A}$ at time step $t$ (Definition 2, step 4). -/
def decodedSecretRV (strat : AASStrategy L T Y X n) (aas : AdditiveAccessStructure L T)
    (t : Fin T) (A : Finset L) (ω : Fin n → (Y × (∀ l : L, X l))) :
    Option (Fin (strat.keyCard t)) :=
  strat.decode t A (dmsBlockCoalitionRV n A ω) (strat.msgHistoryRV aas t ω)
/-- Definitional unfolding of `AASStrategy.decodedSecretRV`. -/
lemma decodedSecretRV_def (strat : AASStrategy L T Y X n) (aas : AdditiveAccessStructure L T)
    (t : Fin T) (A : Finset L) :
    strat.decodedSecretRV aas t A =
      fun ω ↦ strat.decode t A (dmsBlockCoalitionRV n A ω) (strat.msgHistoryRV aas t ω) := rfl
@[simp, grind =] lemma decodedSecretRV_apply (strat : AASStrategy L T Y X n)
    (aas : AdditiveAccessStructure L T) (t : Fin T) (A : Finset L)
    (ω : Fin n → (Y × (∀ l : L, X l))) :
    strat.decodedSecretRV aas t A ω =
      strat.decode t A (dmsBlockCoalitionRV n A ω) (strat.msgHistoryRV aas t ω) := rfl
/-- Normalized secret rate $R_t = \frac{1}{n} \log |\mathcal{S}_t|$ of `strat` at time step $t$. -/
def secretRate (strat : AASStrategy L T Y X n) (t : Fin T) : ℝ :=
  Real.log (strat.keyCard t : ℝ) / (n : ℝ)
/-- Definitional unfolding of `AASStrategy.secretRate`. -/
lemma secretRate_def (strat : AASStrategy L T Y X n) (t : Fin T) :
    strat.secretRate t = Real.log (strat.keyCard t : ℝ) / (n : ℝ) := rfl
/-- The normalized secret rate `strat.secretRate t` is always nonnegative. -/
theorem secretRate_nonneg (strat : AASStrategy L T Y X n) (t : Fin T) :
    0 ≤ strat.secretRate t :=
  div_nonneg (Real.log_nonneg (Nat.one_le_cast.2 (strat.keyCard_pos t))) (Nat.cast_nonneg n)

/-- `strat.secretRV aas t` is measurable on the $n$-block sample space whenever $Y$ is a finite
measurable singleton space. -/
@[fun_prop] theorem measurable_secretRV
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] [∀ l, MeasurableSpace (X l)]
    (strat : AASStrategy L T Y X n) (aas : AdditiveAccessStructure L T) (t : Fin T) :
    Measurable (strat.secretRV aas t) :=
  (Measurable.of_discrete (f := fun y : Fin n → Y ↦ strat.dealerSecret aas y t)).comp
    (measurable_dmsBlockDealerRV n)

/-- `strat.msgRV aas t` is measurable on the $n$-block sample space whenever $Y$ is a finite
measurable singleton space. -/
@[fun_prop] theorem measurable_msgRV
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] [∀ l, MeasurableSpace (X l)]
    (strat : AASStrategy L T Y X n) (aas : AdditiveAccessStructure L T) (t : Fin T) :
    Measurable (strat.msgRV aas t) :=
  (Measurable.of_discrete (f := fun y : Fin n → Y ↦ strat.dealerMsg aas y t)).comp
    (measurable_dmsBlockDealerRV n)

/-- `strat.msgHistoryRV aas t` is measurable on the $n$-block sample space whenever $Y$ is a finite
measurable singleton space. -/
@[fun_prop] theorem measurable_msgHistoryRV
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] [∀ l, MeasurableSpace (X l)]
    (strat : AASStrategy L T Y X n) (aas : AdditiveAccessStructure L T) (t : Fin T) :
    Measurable (strat.msgHistoryRV aas t) :=
  (Measurable.of_discrete
    (f := fun (y : Fin n → Y) (i : {i : Fin T // i ≤ t}) ↦ strat.dealerMsg aas y i.1)).comp
    (measurable_dmsBlockDealerRV n)
end AASStrategy
export AASStrategy
  (dealerStep dealerSecret dealerMsg dealerSecret_eq dealerMsg_eq
   ofDirectEncoding dealerSecret_ofDirectEncoding dealerMsg_ofDirectEncoding
   secretRV secretRV_def secretRV_apply msgRV msgRV_def msgRV_apply
   msgHistoryRV msgHistoryRV_def msgHistoryRV_apply
   decodedSecretRV decodedSecretRV_def decodedSecretRV_apply
   secretRate secretRate_def secretRate_nonneg
   measurable_secretRV measurable_msgRV measurable_msgHistoryRV)
/-- **Decoding error probability** $\mathbb{P}[\hat{S}_t(\mathcal{A}) \ne S_t]$ at time step $t$
for coalition $\mathcal{A}$ (`\label{Achievability Definition: Reliability}`, Definition 3 of
Miller–Chou, arXiv:2601.09640). -/
def decodingErrorProb [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (strat : AASStrategy L T Y X n)
    (aas : AdditiveAccessStructure L T) (t : Fin T) (A : Finset L) : ℝ :=
  ((dmsBlockPMF p n).toMeasure).real
    {ω | strat.decodedSecretRV aas t A ω ≠ some (strat.secretRV aas t ω)}
/-- Definitional unfolding of `decodingErrorProb`. -/
lemma decodingErrorProb_def [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (strat : AASStrategy L T Y X n)
    (aas : AdditiveAccessStructure L T) (t : Fin T) (A : Finset L) :
    decodingErrorProb p strat aas t A =
      ((dmsBlockPMF p n).toMeasure).real
        {ω | strat.decodedSecretRV aas t A ω ≠ some (strat.secretRV aas t ω)} := rfl
/-- `decodingErrorProb` is nonnegative. -/
theorem decodingErrorProb_nonneg [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (strat : AASStrategy L T Y X n)
    (aas : AdditiveAccessStructure L T) (t : Fin T) (A : Finset L) :
    0 ≤ decodingErrorProb p strat aas t A := measureReal_nonneg
/-- `decodingErrorProb` is at most $1$. -/
theorem decodingErrorProb_le_one [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (strat : AASStrategy L T Y X n)
    (aas : AdditiveAccessStructure L T) (t : Fin T) (A : Finset L) :
    decodingErrorProb p strat aas t A ≤ 1 := by
  rw [decodingErrorProb_def]
  have h := measureReal_mono (μ := (dmsBlockPMF p n).toMeasure)
    (Set.subset_univ {ω | strat.decodedSecretRV aas t A ω ≠ some (strat.secretRV aas t ω)})
  rwa [probReal_univ] at h
/-- **Secrecy leakage** $I(S_t; M^t, X_{\mathcal{U}}^n)$ at time step $t$ to unauthorized
coalition $\mathcal{U}$ (`\label{Achievability Definition: Secrecy}`, Definition 3 of
Miller–Chou, arXiv:2601.09640). -/
def secrecyLeakage [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (strat : AASStrategy L T Y X n)
    (aas : AdditiveAccessStructure L T) (t : Fin T) (U : Finset L) : ℝ :=
  (mutualInfoRV (strat.secretRV aas t)
    (fun ω ↦ (strat.msgHistoryRV aas t ω, dmsBlockCoalitionRV n U ω))
    (dmsBlockPMF p n).toMeasure).toReal
/-- Definitional unfolding of `secrecyLeakage`. -/
lemma secrecyLeakage_def [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (strat : AASStrategy L T Y X n)
    (aas : AdditiveAccessStructure L T) (t : Fin T) (U : Finset L) :
    secrecyLeakage p strat aas t U =
      (mutualInfoRV (strat.secretRV aas t)
        (fun ω ↦ (strat.msgHistoryRV aas t ω, dmsBlockCoalitionRV n U ω))
        (dmsBlockPMF p n).toMeasure).toReal := rfl
/-- `secrecyLeakage` is nonnegative. -/
theorem secrecyLeakage_nonneg [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (strat : AASStrategy L T Y X n)
    (aas : AdditiveAccessStructure L T) (t : Fin T) (U : Finset L) :
    0 ≤ secrecyLeakage p strat aas t U := ENNReal.toReal_nonneg
/-- **Secret uniformity deficit** $\log |\mathcal{S}_t| - H(S_t)$ at time step $t$
(`\label{Achievability Definition: Secret Uniformity}`, Definition 3 of Miller–Chou,
arXiv:2601.09640). -/
def uniformityDeficit [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (strat : AASStrategy L T Y X n)
    (aas : AdditiveAccessStructure L T) (t : Fin T) : ℝ :=
  Real.log (strat.keyCard t : ℝ) -
    shannonEntropyRVReal (strat.secretRV aas t) (dmsBlockPMF p n).toMeasure
/-- Definitional unfolding of `uniformityDeficit`. -/
lemma uniformityDeficit_def [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (strat : AASStrategy L T Y X n)
    (aas : AdditiveAccessStructure L T) (t : Fin T) :
    uniformityDeficit p strat aas t =
      Real.log (strat.keyCard t : ℝ) -
        shannonEntropyRVReal (strat.secretRV aas t) (dmsBlockPMF p n).toMeasure := rfl
/-- `uniformityDeficit` is always nonnegative ($\log |\mathcal{S}_t| - H(S_t) \ge 0$). -/
theorem uniformityDeficit_nonneg [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (strat : AASStrategy L T Y X n)
    (aas : AdditiveAccessStructure L T) (t : Fin T) :
    0 ≤ uniformityDeficit p strat aas t := by
  rw [uniformityDeficit_def, shannonEntropyRVReal_def, sub_nonneg]
  simpa [Fintype.card_fin] using
    shannonEntropyReal_le_log_card (((dmsBlockPMF p n).toMeasure).map (strat.secretRV aas t))
/-- **Achievable Secret Rate Tuple for an Additive Access Structure**
(`\label{Achievability Definition}`, Definition 3 of Miller–Chou, arXiv:2601.09640):
a rate tuple $R : \mathrm{Fin}\,T \to \mathbb{R}$ is achievable for discrete memoryless source
$p$ and Additive Access Structure `aas` if there exists a sequence of strategies
$(\mathrm{strat}_n)_{n \in \mathbb{N}}$ whose secret rates converge to $R_t$ and whose
decoding error probabilities, secrecy leakages, and uniformity deficits converge to $0$. -/
def IsAchievableAASRateTuple [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (R : Fin T → ℝ) : Prop :=
  ∃ strat : ∀ n : ℕ, AASStrategy L T Y X n, ∀ t : Fin T,
    Filter.Tendsto (fun n ↦ (strat n).secretRate t) Filter.atTop (nhds (R t)) ∧
    (∀ A ∈ aas.auth t,
      Filter.Tendsto (fun n ↦ decodingErrorProb p (strat n) aas t A) Filter.atTop (nhds 0)) ∧
    (∀ U ∈ aas.unauth t,
      Filter.Tendsto (fun n ↦ secrecyLeakage p (strat n) aas t U) Filter.atTop (nhds 0)) ∧
    Filter.Tendsto (fun n ↦ uniformityDeficit p (strat n) aas t) Filter.atTop (nhds 0)
/-- Definitional unfolding of `IsAchievableAASRateTuple`. -/
lemma isAchievableAASRateTuple_def [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (R : Fin T → ℝ) :
    IsAchievableAASRateTuple p aas R =
      (∃ strat : ∀ n : ℕ, AASStrategy L T Y X n, ∀ t : Fin T,
        Filter.Tendsto (fun n ↦ (strat n).secretRate t) Filter.atTop (nhds (R t)) ∧
        (∀ A ∈ aas.auth t,
          Filter.Tendsto (fun n ↦ decodingErrorProb p (strat n) aas t A) Filter.atTop (nhds 0)) ∧
        (∀ U ∈ aas.unauth t,
          Filter.Tendsto (fun n ↦ secrecyLeakage p (strat n) aas t U) Filter.atTop (nhds 0)) ∧
        Filter.Tendsto (fun n ↦ uniformityDeficit p (strat n) aas t) Filter.atTop (nhds 0)) := rfl
@[simp, grind =] lemma isAchievableAASRateTuple_iff
    [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    {p : PMF (Y × (∀ l : L, X l))} {aas : AdditiveAccessStructure L T} {R : Fin T → ℝ} :
    IsAchievableAASRateTuple p aas R ↔
      ∃ strat : ∀ n : ℕ, AASStrategy L T Y X n, ∀ t : Fin T,
        Filter.Tendsto (fun n ↦ (strat n).secretRate t) Filter.atTop (nhds (R t)) ∧
        (∀ A ∈ aas.auth t,
          Filter.Tendsto (fun n ↦ decodingErrorProb p (strat n) aas t A) Filter.atTop (nhds 0)) ∧
        (∀ U ∈ aas.unauth t,
          Filter.Tendsto (fun n ↦ secrecyLeakage p (strat n) aas t U) Filter.atTop (nhds 0)) ∧
        Filter.Tendsto (fun n ↦ uniformityDeficit p (strat n) aas t) Filter.atTop (nhds 0) :=
  Iff.rfl
private lemma tendsto_finset_sup'_nhds_zero_iff {α : Type*} {S : Finset α} (hS : S.Nonempty)
    {f : α → ℕ → ℝ} (hf_nn : ∀ a ∈ S, ∀ n : ℕ, 0 ≤ f a n) :
    Filter.Tendsto (fun n ↦ S.sup' hS (fun a ↦ f a n)) Filter.atTop (nhds 0) ↔
      ∀ a ∈ S, Filter.Tendsto (fun n ↦ f a n) Filter.atTop (nhds 0) := by
  refine ⟨fun hsup a ha ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hsup (hf_nn a ha) (fun n ↦ Finset.le_sup' (fun b ↦ f b n) ha), ?_⟩
  clear hf_nn
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => intro h; simpa using h a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    intro h
    have ha_tendsto : Filter.Tendsto (fun n ↦ f a n) Filter.atTop (nhds 0) :=
      h a (Finset.mem_cons_self a s)
    have hs_tendsto : Filter.Tendsto (fun n ↦ s.sup' hs (fun b ↦ f b n)) Filter.atTop (nhds 0) :=
      ih fun b hb ↦ h b (Finset.mem_cons_of_mem hb)
    have hmax : Filter.Tendsto (fun n ↦ max (f a n) (s.sup' hs (fun b ↦ f b n)))
        Filter.atTop (nhds (max 0 0)) := ha_tendsto.max hs_tendsto
    rw [max_self] at hmax
    exact hmax.congr fun n ↦ (Finset.sup'_cons hs (fun b ↦ f b n)).symm
/-- Equivalence between maximum-over-$\mathbb{A}_t$ reliability and coalition-wise reliability
(`\label{Achievability Definition: Reliability}`). -/
theorem tendsto_sup'_decodingErrorProb_iff [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (strat : ∀ n : ℕ, AASStrategy L T Y X n)
    (aas : AdditiveAccessStructure L T) (t : Fin T) :
    Filter.Tendsto
        (fun n ↦ (aas.auth t).sup' (aas.auth_nonempty t)
          (fun A ↦ decodingErrorProb p (strat n) aas t A))
        Filter.atTop (nhds 0) ↔
      ∀ A ∈ aas.auth t,
        Filter.Tendsto (fun n ↦ decodingErrorProb p (strat n) aas t A) Filter.atTop (nhds 0) :=
  tendsto_finset_sup'_nhds_zero_iff (aas.auth_nonempty t)
    fun A _ n ↦ decodingErrorProb_nonneg p (strat n) aas t A
/-- Equivalence between maximum-over-$\mathbb{U}_t$ secrecy and coalition-wise secrecy
(`\label{Achievability Definition: Secrecy}`). -/
theorem tendsto_sup'_secrecyLeakage_iff [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (strat : ∀ n : ℕ, AASStrategy L T Y X n)
    (aas : AdditiveAccessStructure L T) (t : Fin T) (hunauth : (aas.unauth t).Nonempty) :
    Filter.Tendsto
        (fun n ↦ (aas.unauth t).sup' hunauth
          (fun U ↦ secrecyLeakage p (strat n) aas t U))
        Filter.atTop (nhds 0) ↔
      ∀ U ∈ aas.unauth t,
        Filter.Tendsto (fun n ↦ secrecyLeakage p (strat n) aas t U) Filter.atTop (nhds 0) :=
  tendsto_finset_sup'_nhds_zero_iff hunauth
    fun U _ n ↦ secrecyLeakage_nonneg p (strat n) aas t U
/-- Equivalence of `IsAchievableAASRateTuple` with the `Finset.sup'` formulation over
$\mathbb{A}_t$ and $\mathbb{U}_t$ matching Definition 3 (`\label{Achievability Definition}`)
of Miller–Chou, arXiv:2601.09640. -/
theorem isAchievableAASRateTuple_iff_sup' [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (hunauth : ∀ t : Fin T, (aas.unauth t).Nonempty) (R : Fin T → ℝ) :
    IsAchievableAASRateTuple p aas R ↔
      ∃ strat : ∀ n : ℕ, AASStrategy L T Y X n, ∀ t : Fin T,
        Filter.Tendsto (fun n ↦ (strat n).secretRate t) Filter.atTop (nhds (R t)) ∧
        Filter.Tendsto
          (fun n ↦ (aas.auth t).sup' (aas.auth_nonempty t)
            (fun A ↦ decodingErrorProb p (strat n) aas t A))
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto
          (fun n ↦ (aas.unauth t).sup' (hunauth t)
            (fun U ↦ secrecyLeakage p (strat n) aas t U))
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun n ↦ uniformityDeficit p (strat n) aas t) Filter.atTop (nhds 0) := by
  rw [isAchievableAASRateTuple_iff]
  refine exists_congr fun strat ↦ forall_congr' fun t ↦ ?_
  rw [tendsto_sup'_decodingErrorProb_iff, tendsto_sup'_secrecyLeakage_iff]
/-- **Secret Capacity Tuple for an Additive Access Structure**
(Section III, Theorem 3 / Appendix Proposition 1 of Miller–Chou, arXiv:2601.09640):
$C : \mathrm{Fin}\,T \to \mathbb{R}$ is the secret capacity tuple for `(p, aas)` if $C$ is
achievable and componentwise upper-bounds every achievable rate tuple $R$. -/
def IsAASCapacityTuple [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (C : Fin T → ℝ) : Prop :=
  IsAchievableAASRateTuple p aas C ∧
    ∀ R : Fin T → ℝ, IsAchievableAASRateTuple p aas R → ∀ t : Fin T, R t ≤ C t
/-- Definitional unfolding of `IsAASCapacityTuple`. -/
lemma isAASCapacityTuple_def [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (C : Fin T → ℝ) :
    IsAASCapacityTuple p aas C =
      (IsAchievableAASRateTuple p aas C ∧
        ∀ R : Fin T → ℝ, IsAchievableAASRateTuple p aas R → ∀ t : Fin T, R t ≤ C t) := rfl
@[simp, grind =] lemma isAASCapacityTuple_iff
    [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    {p : PMF (Y × (∀ l : L, X l))} {aas : AdditiveAccessStructure L T} {C : Fin T → ℝ} :
    IsAASCapacityTuple p aas C ↔
      IsAchievableAASRateTuple p aas C ∧
        ∀ R : Fin T → ℝ, IsAchievableAASRateTuple p aas R → ∀ t : Fin T, R t ≤ C t := Iff.rfl
/-- An AAS secret capacity tuple is unique whenever it exists. -/
theorem IsAASCapacityTuple.unique [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    {p : PMF (Y × (∀ l : L, X l))} {aas : AdditiveAccessStructure L T}
    {C₁ C₂ : Fin T → ℝ}
    (h₁ : IsAASCapacityTuple p aas C₁) (h₂ : IsAASCapacityTuple p aas C₂) :
    C₁ = C₂ :=
  funext fun t ↦ le_antisymm (h₂.2 C₁ h₁.1 t) (h₁.2 C₂ h₂.1 t)

/-- Every achievable secret rate tuple is componentwise nonnegative ($0 \le R_t$). -/
theorem IsAchievableAASRateTuple.nonneg [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    {p : PMF (Y × (∀ l : L, X l))} {aas : AdditiveAccessStructure L T} {R : Fin T → ℝ}
    (hR : IsAchievableAASRateTuple p aas R) (t : Fin T) : 0 ≤ R t := by
  obtain ⟨strat, hstrat⟩ := hR
  exact ge_of_tendsto (hstrat t).1
    (Filter.Eventually.of_forall fun n ↦ (strat n).secretRate_nonneg t)

end SecretSharingStrategy
end Papers.arxiv_2601_09640
end
