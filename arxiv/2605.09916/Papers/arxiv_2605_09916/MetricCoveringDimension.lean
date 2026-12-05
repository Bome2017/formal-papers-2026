module

public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support

import PaperLib.Topology.Dimension.LocalDimension

/-!
# Metric Covering Dimension and Support-Dimension Stratification

For a pseudometric or metric space $X$, this module develops covering dimension by open balls
(`HasBallCoveringDimLE`), the subset and ambient metric covering dimensions
$\xi_X(S), \xi_X \in \mathbb{N}_\infty$ (`metricCoveringDimSet`, `metricCoveringDim`),
closed-subset monotonicity, invariance under isometric equivalences of pairs, vanishing on finite
subsets of metric spaces, comparison with Lebesgue covering dimension
(`coveringDim_le_metricCoveringDim`), and the exact evaluation $\xi_{\mathbb{R}} = 1$
(`metricCoveringDim_real`).

On Borel probability spaces, it introduces the support-dimension filtration
$\Omega_n(X), \Omega_\infty(X)$ (`supportDimSubspace`, `supportDimSubspaceENat`), the associated
support-dimension stratification $P_d(X)$ (`supportDimStratum`), and the space $E(X)$ of finitely
supported empirical probability measures (`empiricalMeasures`) with $E(X) \subseteq \Omega_0(X)$,
together with concrete discrete and continuous intended-domain witnesses in $P_0(\mathbb{R})$ and
$P_1(\mathbb{R})$.

## Main declarations

- `HasBallCoveringDimLE`, `metricCoveringDimSet`, `metricCoveringDim`:
  ball-refinement covering dimension predicate and $\mathbb{N}_\infty$-valued metric covering
  dimension $\xi_X(S), \xi_X$.
- `HasBallCoveringDimLE.exists_ball_refinement_of_indexed`,
  `HasBallCoveringDimLE.exists_fin_ball_refinement_of_isCompact`: indexed-cover and
  finite-distinct-ball compact-cover eliminators.
- `hasBallCoveringDimLE_of_isClosed_subset`, `metricCoveringDimSet_le_of_isClosed_subset`,
  `metricCoveringDimSet_le_of_isClosed`: closed-subset monotonicity of $\xi_X$.
- `hasBallCoveringDimLE_iff_of_isometryEquiv`, `metricCoveringDimSet_eq_of_isometryEquiv`,
  `metricCoveringDim_congr_of_isometryEquiv`: invariance of $\xi_X$ under isometries of pairs.
- `hasBallCoveringDimLE_zero_of_finite`, `metricCoveringDimSet_eq_zero_of_finite`,
  `HasBallCoveringDimLE.hasCoveringDimLE`, `coveringDim_le_metricCoveringDim`,
  `hasBallCoveringDimLE_real_one`, `metricCoveringDim_real`,
  `metricCoveringDimSet_Icc_of_lt`: finite sets, Lebesgue lower bound, and $\xi_{\mathbb{R}} = 1$.
- `supportDimSubspace`, `supportDimSubspaceENat`, `supportDimStratum`,
  `supportDimStratum_eq_empty_of_lt`: filtration $\Omega_n(X)$ and stratification $P_d(X)$ of
  $P(X)$ by support dimension.
- `empiricalMeasures`, `empiricalMeasures_subset_supportDimSubspace_zero`,
  `twoAtomEmpiricalReal`, `uniformIccZeroOne`:
  empirical measures $E(X) \subseteq \Omega_0(X)$ and concrete witnesses in $P_0(\mathbb{R})$ and
  $P_1(\mathbb{R})$.

## Source correspondence

- `\label{S:ndim}` (`arXiv:2605.09916`, Section 3 — covering dimension by balls and
  $\xi_X(S), \xi_X$): `HasBallCoveringDimLE`, `hasBallCoveringDimLE_def`,
  `hasBallCoveringDimLE_iff`, `hasBallCoveringDimLE_iff_finset`, `HasBallCoveringDimLE.mono`,
  `HasBallCoveringDimLE.exists_ball_refinement_of_indexed`,
  `HasBallCoveringDimLE.exists_fin_ball_refinement_of_isCompact`, `metricCoveringDimSet`,
  `metricCoveringDim`, `metricCoveringDimSet_le_nat_iff`, `metricCoveringDim_le_nat_iff`,
  `metricCoveringDimSet_empty`.
- `\label{S:ndim}` (`arXiv:2605.09916`, Section 3 — closed-subset monotonicity and isometric
  invariance of pairs): `hasBallCoveringDimLE_of_isClosed_subset`,
  `metricCoveringDimSet_le_of_isClosed_subset`, `metricCoveringDimSet_le_of_isClosed`,
  `hasBallCoveringDimLE_iff_of_isometryEquiv`, `metricCoveringDimSet_eq_of_isometryEquiv`,
  `metricCoveringDim_congr_of_isometryEquiv`.
- `\label{S:ndim}` (`arXiv:2605.09916`, Section 3 — finite sets, Lebesgue covering dimension
  bound, and $\xi_{\mathbb{R}} = 1$): `hasBallCoveringDimLE_zero_of_finite`,
  `metricCoveringDimSet_eq_zero_of_finite`, `HasBallCoveringDimLE.hasCoveringDimLE_subtype`,
  `HasBallCoveringDimLE.hasCoveringDimLE`,
  `hasCoveringDimLE_of_isClosed_of_hasBallCoveringDimLE`,
  `coveringDim_le_metricCoveringDimSet`, `coveringDim_le_metricCoveringDim`,
  `one_le_metricCoveringDim_real`, `hasBallCoveringDimLE_real_one`, `metricCoveringDim_real`,
  `metricCoveringDimSet_Icc_of_lt`.
- `\label{S:ndim}` (`arXiv:2605.09916`, Section 3 — filtration $\Omega_n(X)$ and stratification
  $P_n(X), P_\infty(X)$): `supportDimSubspace`, `supportDimSubspaceENat`,
  `supportDimSubspace_mono`, `supportDimSubspaceENat_mono`, `supportDimStratum`,
  `mem_supportDimStratum_iff`, `pairwise_disjoint_supportDimStratum`,
  `iUnion_supportDimStratum`, `supportDimStratum_eq_empty_of_lt`,
  `supportDimSubspace_eq_univ_of_metricCoveringDim_le`.
- `\label{EX:empiric}` (`arXiv:2605.09916`, Section 3): `empiricalMeasures`,
  `diracProba_mem_empiricalMeasures`, `support_sum_ofReal_smul_dirac`,
  `support_subset_range_of_eq_sum_dirac`, `finite_support_of_mem_empiricalMeasures`,
  `empiricalMeasures_subset_supportDimSubspace_zero`,
  `empiricalMeasures_subset_supportDimStratum_zero`,
  `twoAtomEmpiricalReal_mem_supportDimStratum_zero`,
  `uniformIccZeroOne_mem_supportDimStratum_one`.
-/

@[expose] public section

namespace Papers.arxiv_2605_09916

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

section BallCoveringDimension

/-- Characterization of `HasCoverOrderLE (Subtype.val : 𝒲 → Set X) n` via finite subcollections
`ℱ : Finset (Set X)` of `𝒲`. -/
theorem hasCoverOrderLE_subtypeVal_iff {X : Type*} {𝒲 : Set (Set X)} {n : ℕ} :
    HasCoverOrderLE (Subtype.val : 𝒲 → Set X) n ↔
      ∀ ℱ : Finset (Set X), (ℱ : Set (Set X)) ⊆ 𝒲 → n + 1 < ℱ.card → (⋂ B ∈ ℱ, B) = ∅ := by
  refine ⟨fun h ℱ hℱ hcard ↦ ?_, fun h S hcard ↦ ?_⟩
  · let e : {B // B ∈ ℱ} ↪ 𝒲 := ⟨fun b ↦ ⟨b.1, hℱ b.2⟩,
      fun b₁ b₂ heq ↦ Subtype.ext (congrArg (Subtype.val : 𝒲 → Set X) heq)⟩
    have hempty := h (ℱ.attach.map e) (by simpa using hcard)
    refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have hx' : x ∈ ⋂ j ∈ ℱ.attach.map e, (j : Set X) := mem_iInter₂.mpr fun j hj ↦ by
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hj; exact mem_iInter₂.mp hx b.1 b.2
    exact notMem_empty x (hempty ▸ hx')
  · let ℱ : Finset (Set X) := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hℱ : (ℱ : Set (Set X)) ⊆ 𝒲 := fun B hB ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hB); exact j.2
    simpa [ℱ] using h ℱ hℱ (by simpa [ℱ] using hcard)

variable (X : Type*) [PseudoMetricSpace X] in
/-- A subset $S \subseteq X$ has covering dimension by open balls at most $n$ if every cover of $S$
by open subsets of $X$ admits a refinement by positive-radius open balls of $X$ covering $S$ with
intersection order at most $n$. -/
def HasBallCoveringDimLE (S : Set X) (n : ℕ) : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → S ⊆ ⋃₀ 𝒰 →
    ∃ 𝒲 : Set (Set X), (∀ B ∈ 𝒲, ∃ x : X, ∃ r > 0, B = ball x r) ∧
      (∀ B ∈ 𝒲, ∃ U ∈ 𝒰, B ⊆ U) ∧ S ⊆ ⋃₀ 𝒲 ∧
      HasCoverOrderLE (Subtype.val : 𝒲 → Set X) n

variable (X : Type*) [PseudoMetricSpace X] in
/-- Definitional formula for `HasBallCoveringDimLE`. -/
theorem hasBallCoveringDimLE_def (S : Set X) (n : ℕ) :
    HasBallCoveringDimLE X S n =
      (∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → S ⊆ ⋃₀ 𝒰 →
        ∃ 𝒲 : Set (Set X), (∀ B ∈ 𝒲, ∃ x : X, ∃ r > 0, B = ball x r) ∧
          (∀ B ∈ 𝒲, ∃ U ∈ 𝒰, B ⊆ U) ∧ S ⊆ ⋃₀ 𝒲 ∧
          HasCoverOrderLE (Subtype.val : 𝒲 → Set X) n) := rfl

section PseudoMetric
variable {X : Type*} [PseudoMetricSpace X]

@[grind =]
theorem hasBallCoveringDimLE_iff {S : Set X} {n : ℕ} :
    HasBallCoveringDimLE X S n ↔
      ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → S ⊆ ⋃₀ 𝒰 →
        ∃ 𝒲 : Set (Set X), (∀ B ∈ 𝒲, ∃ x : X, ∃ r > 0, B = ball x r) ∧
          (∀ B ∈ 𝒲, ∃ U ∈ 𝒰, B ⊆ U) ∧ S ⊆ ⋃₀ 𝒲 ∧
          HasCoverOrderLE (Subtype.val : 𝒲 → Set X) n := Iff.rfl

/-- Explicit `Finset (Set X)` characterization of `HasBallCoveringDimLE`. -/
theorem hasBallCoveringDimLE_iff_finset {S : Set X} {n : ℕ} :
    HasBallCoveringDimLE X S n ↔
      ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → S ⊆ ⋃₀ 𝒰 →
        ∃ 𝒲 : Set (Set X), (∀ B ∈ 𝒲, ∃ x : X, ∃ r > 0, B = ball x r) ∧
          (∀ B ∈ 𝒲, ∃ U ∈ 𝒰, B ⊆ U) ∧ S ⊆ ⋃₀ 𝒲 ∧
          ∀ ℱ : Finset (Set X), (ℱ : Set (Set X)) ⊆ 𝒲 → n + 1 < ℱ.card → (⋂ B ∈ ℱ, B) = ∅ := by
  simp_rw [hasBallCoveringDimLE_iff, hasCoverOrderLE_subtypeVal_iff]

/-- Monotonicity of `HasBallCoveringDimLE` in the dimension bound. -/
theorem HasBallCoveringDimLE.mono {S : Set X} {m n : ℕ} (hmn : m ≤ n)
    (h : HasBallCoveringDimLE X S m) : HasBallCoveringDimLE X S n := fun 𝒰 h𝒰 hcov ↦
  let ⟨𝒲, hB, href, hWcov, hord⟩ := h 𝒰 h𝒰 hcov; ⟨𝒲, hB, href, hWcov, hord.mono hmn⟩

variable (X) in
/-- The empty subset of any pseudometric space has ball-covering dimension at most $n$. -/
theorem hasBallCoveringDimLE_empty (n : ℕ) : HasBallCoveringDimLE X ∅ n :=
  fun _ _ _ ↦ ⟨∅, by simp, by simp, by simp, fun S hS ↦ by
    have : S = ∅ := Finset.eq_empty_of_isEmpty S; subst this; simp at hS⟩

/-- Indexed-cover eliminator for `HasBallCoveringDimLE`, accepting an open cover `U : ι → Set X`
indexed by any universe. -/
theorem HasBallCoveringDimLE.exists_ball_refinement_of_indexed {S : Set X} {n : ℕ}
    (h : HasBallCoveringDimLE X S n) {ι : Sort*} {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) (hcov : S ⊆ ⋃ i, U i) :
    ∃ 𝒲 : Set (Set X), (∀ B ∈ 𝒲, ∃ x : X, ∃ r > 0, B = ball x r) ∧
      (∀ B ∈ 𝒲, ∃ i, B ⊆ U i) ∧ S ⊆ ⋃₀ 𝒲 ∧
      HasCoverOrderLE (Subtype.val : 𝒲 → Set X) n := by
  obtain ⟨𝒲, hB, href, hWcov, hord⟩ := h (range U)
    (by rintro _ ⟨i, rfl⟩; exact hU i) (by rwa [sUnion_range])
  exact ⟨𝒲, hB, fun B hBW ↦ let ⟨_, ⟨i, rfl⟩, hBU⟩ := href B hBW; ⟨i, hBU⟩, hWcov, hord⟩

/-- Compact-subset finiteness eliminator: any indexed open cover of a nonempty compact set `K`
satisfying `HasBallCoveringDimLE X K n` admits a refinement by `N + 1` pairwise distinct open balls
of positive radius with intersection order at most `n`. -/
theorem HasBallCoveringDimLE.exists_fin_ball_refinement_of_isCompact {K : Set X} {n : ℕ}
    (hdim : HasBallCoveringDimLE X K n) (hK : IsCompact K) (hKne : K.Nonempty)
    {ι : Sort*} {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hcov : K ⊆ ⋃ i, U i) :
    ∃ (N : ℕ) (a : Fin (N + 1) → X) (r : Fin (N + 1) → ℝ),
      (∀ j, 0 < r j) ∧ Function.Injective (fun j ↦ ball (a j) (r j)) ∧
      (∀ j, ∃ i, ball (a j) (r j) ⊆ U i) ∧ K ⊆ (⋃ j, ball (a j) (r j)) ∧
      HasCoverOrderLE (fun j ↦ ball (a j) (r j)) n := by
  classical
  obtain ⟨𝒲, hB, href, hWcov, hord⟩ := hdim.exists_ball_refinement_of_indexed hU hcov
  have hWo : ∀ B : 𝒲, IsOpen (B : Set X) := fun B ↦
    let ⟨_, _, _, hBr⟩ := hB B.1 B.2; hBr ▸ isOpen_ball
  obtain ⟨ℱ, hℱ_cov⟩ := hK.elim_finite_subcover (fun B : 𝒲 ↦ (B : Set X)) hWo
    (by rwa [← sUnion_eq_iUnion])
  have hℱ_ne : ℱ.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hKne; obtain ⟨B, hBℱ, -⟩ := mem_iUnion₂.mp (hℱ_cov hx₀); exact ⟨B, hBℱ⟩
  have hpos : 0 < ℱ.card := Finset.card_pos.mpr hℱ_ne
  let N : ℕ := ℱ.card - 1
  let e : Fin (N + 1) ≃ ℱ := (finCongr (by omega : N + 1 = ℱ.card)).trans ℱ.equivFin.symm
  choose a r hr_pos hball using fun j : Fin (N + 1) ↦ hB (e j).1.1 (e j).1.2
  have hball_eq : ∀ j, ball (a j) (r j) = ((e j).1 : Set X) := fun j ↦ (hball j).symm
  refine ⟨N, a, r, hr_pos, fun j₁ j₂ heq ↦ ?_, fun j ↦ hball_eq j ▸ href (e j).1.1 (e j).1.2,
    fun x hxK ↦ ?_, fun S hS ↦ ?_⟩
  · dsimp only at heq; rw [hball_eq j₁, hball_eq j₂] at heq
    exact e.injective (Subtype.ext (Subtype.ext heq))
  · obtain ⟨B, hBℱ, hxB⟩ := mem_iUnion₂.mp (hℱ_cov hxK)
    exact mem_iUnion.mpr ⟨e.symm ⟨B, hBℱ⟩, by rwa [hball_eq, e.apply_symm_apply]⟩
  · let emb : Fin (N + 1) ↪ 𝒲 := ⟨fun j ↦ (e j).1, fun j₁ j₂ h ↦ e.injective (Subtype.ext h)⟩
    have hempty := hord (S.map emb) (by simpa using hS)
    refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have hx' : x ∈ ⋂ B ∈ S.map emb, (B : Set X) := mem_iInter₂.mpr fun B hBS ↦ by
      obtain ⟨j, hjS, rfl⟩ := Finset.mem_map.mp hBS; exact hball_eq j ▸ mem_iInter₂.mp hx j hjS
    exact notMem_empty x (hempty ▸ hx')

end PseudoMetric

variable (X : Type*) [PseudoMetricSpace X] in
/-- The metric covering dimension $\xi_X(S) \in \mathbb{N}_\infty$ of $S \subseteq X$ in $X$,
defined as the infimum of all $n \in \mathbb{N}$ with `HasBallCoveringDimLE X S n` (and $\top$ if
no such $n$ exists). -/
noncomputable def metricCoveringDimSet (S : Set X) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | HasBallCoveringDimLE X S n})

variable (X : Type*) [PseudoMetricSpace X] in
/-- Definitional formula for `metricCoveringDimSet`. -/
theorem metricCoveringDimSet_def (S : Set X) :
    metricCoveringDimSet X S =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | HasBallCoveringDimLE X S n}) := rfl

variable (X : Type*) [PseudoMetricSpace X] in
/-- The metric covering dimension $\xi_X := \xi_X(X) \in \mathbb{N}_\infty$ of a pseudometric
space $X$. -/
noncomputable def metricCoveringDim : ℕ∞ := metricCoveringDimSet X univ

variable (X : Type*) [PseudoMetricSpace X] in
/-- Definitional formula for `metricCoveringDim`. -/
theorem metricCoveringDim_def : metricCoveringDim X = metricCoveringDimSet X univ := rfl

section Galois
variable {X : Type*} [PseudoMetricSpace X]

/-- Galois characterization: $\xi_X(S) \le n$ iff `HasBallCoveringDimLE X S n` holds. -/
@[grind =]
theorem metricCoveringDimSet_le_nat_iff {S : Set X} {n : ℕ} :
    metricCoveringDimSet X S ≤ n ↔ HasBallCoveringDimLE X S n := by
  refine ⟨fun hle ↦ ?_, fun h ↦ sInf_le ⟨n, h, rfl⟩⟩
  by_contra hn
  have hlb : ((n + 1 : ℕ) : ℕ∞) ≤ metricCoveringDimSet X S :=
    le_sInf <| by rintro _ ⟨m, hm, rfl⟩; exact_mod_cast not_le.mp fun hmn ↦ hn (hm.mono hmn)
  exact absurd (hlb.trans hle) (by norm_cast; omega)

/-- Galois characterization: $\xi_X \le n$ iff `HasBallCoveringDimLE X univ n` holds. -/
@[grind =]
theorem metricCoveringDim_le_nat_iff {n : ℕ} :
    metricCoveringDim X ≤ n ↔ HasBallCoveringDimLE X univ n := metricCoveringDimSet_le_nat_iff

/-- Characterization of infinite subset metric covering dimension $\xi_X(S) = \top$. -/
theorem metricCoveringDimSet_eq_top_iff {S : Set X} :
    metricCoveringDimSet X S = ⊤ ↔ ∀ n : ℕ, ¬ HasBallCoveringDimLE X S n :=
  ⟨fun h n hn ↦ absurd (h ▸ metricCoveringDimSet_le_nat_iff.mpr hn) (ENat.natCast_lt_top n).not_ge,
    fun h ↦ top_unique <| le_sInf <| by rintro _ ⟨n, hn, rfl⟩; exact (h n hn).elim⟩

variable (X) in
/-- The metric covering dimension of the empty subset is $0$. -/
@[simp, grind =]
theorem metricCoveringDimSet_empty : metricCoveringDimSet X ∅ = 0 :=
  nonpos_iff_eq_zero.mp (metricCoveringDimSet_le_nat_iff.mpr (hasBallCoveringDimLE_empty X 0))

variable (X) in
/-- An empty pseudometric space has metric covering dimension $0$. -/
@[simp, grind =]
theorem metricCoveringDim_of_isEmpty [IsEmpty X] : metricCoveringDim X = 0 := by
  rw [metricCoveringDim_def, eq_empty_of_isEmpty (univ : Set X), metricCoveringDimSet_empty]

end Galois
end BallCoveringDimension

/-! ### Closed-subset monotonicity and isometric invariance -/

section ClosedMonotonicityAndIsometry

/-- Closed-subset monotonicity of `HasBallCoveringDimLE`: if $K \subseteq S \subseteq X$ with $K$
closed in $X$, then `HasBallCoveringDimLE X S n` implies `HasBallCoveringDimLE X K n`. -/
theorem hasBallCoveringDimLE_of_isClosed_subset {X : Type*} [PseudoMetricSpace X] {K S : Set X}
    (hK : IsClosed K) (hKS : K ⊆ S) {n : ℕ} (hS : HasBallCoveringDimLE X S n) :
    HasBallCoveringDimLE X K n := by
  rw [hasBallCoveringDimLE_iff_finset] at hS ⊢
  intro 𝒰 h𝒰_open hK_cov
  have h_open' : ∀ V ∈ insert Kᶜ 𝒰, IsOpen V := by
    rintro V (rfl | hV) <;> [exact hK.isOpen_compl; exact h𝒰_open V hV]
  have hS_cov : S ⊆ ⋃₀ insert Kᶜ 𝒰 := fun x hxS ↦ by
    by_cases hxK : x ∈ K
    · obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp (hK_cov hxK)
      exact mem_sUnion.mpr ⟨U, mem_insert_of_mem _ hU, hxU⟩
    · exact mem_sUnion.mpr ⟨Kᶜ, mem_insert _ _, hxK⟩
  obtain ⟨𝒲', hB', href', hW'cov, hord'⟩ := hS (insert Kᶜ 𝒰) h_open' hS_cov
  refine ⟨{B ∈ 𝒲' | (B ∩ K).Nonempty}, fun B hB ↦ hB' B hB.1, fun B hB ↦ ?_,
    fun x hxK ↦ ?_, fun ℱ hℱ hcard ↦ hord' ℱ (fun B hB ↦ (hℱ hB).1) hcard⟩
  · obtain ⟨y, hyB, hyK⟩ := hB.2
    obtain ⟨V, rfl | hV, hBV⟩ := href' B hB.1
    · exact False.elim (hBV hyB hyK)
    · exact ⟨V, hV, hBV⟩
  · obtain ⟨B, hBW', hxB⟩ := mem_sUnion.mp (hW'cov (hKS hxK))
    exact mem_sUnion.mpr ⟨B, ⟨hBW', ⟨x, hxB, hxK⟩⟩, hxB⟩

/-- Closed-subset monotonicity of $\xi_X$: if $K \subseteq S \subseteq X$ with $K$ closed in $X$,
then $\xi_X(K) \le \xi_X(S)$. -/
theorem metricCoveringDimSet_le_of_isClosed_subset {X : Type*} [PseudoMetricSpace X]
    {K S : Set X} (hK : IsClosed K) (hKS : K ⊆ S) :
    metricCoveringDimSet X K ≤ metricCoveringDimSet X S :=
  sInf_le_sInf (image_mono fun _ ↦ hasBallCoveringDimLE_of_isClosed_subset hK hKS)

/-- Every closed subset $S \subseteq X$ satisfies $\xi_X(S) \le \xi_X$. -/
theorem metricCoveringDimSet_le_of_isClosed {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (hS : IsClosed S) : metricCoveringDimSet X S ≤ metricCoveringDim X :=
  metricCoveringDimSet_le_of_isClosed_subset hS (subset_univ S)

private lemma hasBallCoveringDimLE_image_of_isometryEquiv {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (ϕ : X ≃ᵢ Y) {A : Set X} {n : ℕ}
    (hA : HasBallCoveringDimLE X A n) : HasBallCoveringDimLE Y (ϕ '' A) n := by
  rw [hasBallCoveringDimLE_iff_finset] at hA ⊢
  intro 𝒰 h𝒰_open hcov
  let 𝒰' : Set (Set X) := (fun U : Set Y ↦ ϕ ⁻¹' U) '' 𝒰
  have h𝒰'_open : ∀ V ∈ 𝒰', IsOpen V := by
    rintro _ ⟨U, hU, rfl⟩; exact (h𝒰_open U hU).preimage ϕ.continuous
  have hA_cov : A ⊆ ⋃₀ 𝒰' := fun x hxA ↦ by
    obtain ⟨U, hU, hϕx⟩ := mem_sUnion.mp (hcov (mem_image_of_mem ϕ hxA))
    exact mem_sUnion.mpr ⟨ϕ ⁻¹' U, ⟨U, hU, rfl⟩, hϕx⟩
  obtain ⟨𝒲', hB', href', hW'cov, hord'⟩ := hA 𝒰' h𝒰'_open hA_cov
  refine ⟨(fun B : Set X ↦ ϕ '' B) '' 𝒲', ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨B, hBW', rfl⟩
    obtain ⟨x, r, hr, rfl⟩ := hB' B hBW'; exact ⟨ϕ x, r, hr, ϕ.image_ball x r⟩
  · rintro _ ⟨B, hBW', rfl⟩
    obtain ⟨_, ⟨U, hU, rfl⟩, hBU⟩ := href' B hBW'
    exact ⟨U, hU, (image_mono hBU).trans (image_preimage_subset ϕ U)⟩
  · rintro _ ⟨x, hxA, rfl⟩
    obtain ⟨B, hBW', hxB⟩ := mem_sUnion.mp (hW'cov hxA)
    exact mem_sUnion.mpr ⟨ϕ '' B, ⟨B, hBW', rfl⟩, mem_image_of_mem ϕ hxB⟩
  · intro ℱ hℱ hcard
    let e : Set Y ↪ Set X := ⟨fun C ↦ ϕ ⁻¹' C, ϕ.surjective.preimage_injective⟩
    have hℱ' : ((ℱ.map e : Finset (Set X)) : Set (Set X)) ⊆ 𝒲' := fun D hD ↦ by
      obtain ⟨C, hCℱ, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hD)
      obtain ⟨B, hBW', rfl⟩ := hℱ hCℱ
      simpa [e, preimage_image_eq B ϕ.injective] using hBW'
    have hempty := hord' (ℱ.map e) hℱ' (by simpa using hcard)
    refine eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
    have hx : ϕ.symm y ∈ ⋂ B ∈ ℱ.map e, B := mem_iInter₂.mpr fun D hD ↦ by
      obtain ⟨C, hCℱ, rfl⟩ := Finset.mem_map.mp hD; simpa [e] using mem_iInter₂.mp hy C hCℱ
    exact notMem_empty (ϕ.symm y) (hempty ▸ hx)

/-- Isometric invariance of `HasBallCoveringDimLE` for an isometry of pairs
$\phi : (X, A) \to (Y, B)$ with $\phi(A) = B$. -/
theorem hasBallCoveringDimLE_iff_of_isometryEquiv {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (ϕ : X ≃ᵢ Y) {A : Set X} {B : Set Y}
    (hAB : ϕ '' A = B) {n : ℕ} :
    HasBallCoveringDimLE X A n ↔ HasBallCoveringDimLE Y B n := by
  subst hAB
  refine ⟨hasBallCoveringDimLE_image_of_isometryEquiv ϕ, fun h ↦ ?_⟩
  have hsymm : ϕ.symm '' (ϕ '' A) = A := by ext x; simp
  exact hsymm ▸ hasBallCoveringDimLE_image_of_isometryEquiv ϕ.symm h

/-- Isometric invariance of `metricCoveringDimSet` for an isometry of pairs
$\phi : (X, A) \to (Y, B)$ with $\phi(A) = B$. -/
theorem metricCoveringDimSet_eq_of_isometryEquiv {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (ϕ : X ≃ᵢ Y) {A : Set X} {B : Set Y}
    (hAB : ϕ '' A = B) :
    metricCoveringDimSet X A = metricCoveringDimSet Y B := by
  simp only [metricCoveringDimSet_def, hasBallCoveringDimLE_iff_of_isometryEquiv ϕ hAB]

/-- Isometric spaces have equal metric covering dimension $\xi_X = \xi_Y$. -/
theorem metricCoveringDim_congr_of_isometryEquiv {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (ϕ : X ≃ᵢ Y) :
    metricCoveringDim X = metricCoveringDim Y :=
  metricCoveringDimSet_eq_of_isometryEquiv ϕ (image_univ_of_surjective ϕ.surjective)

end ClosedMonotonicityAndIsometry

/-! ### Finite sets, comparison with Lebesgue covering dimension, and $\xi_{\mathbb{R}} = 1$ -/

section FiniteSetsAndLebesgueBound

/-- Every finite subset of a metric space has covering dimension by open balls at most $0$. -/
theorem hasBallCoveringDimLE_zero_of_finite {X : Type*} [MetricSpace X] {S : Set X}
    (hS : S.Finite) : HasBallCoveringDimLE X S 0 := by
  classical
  rw [hasBallCoveringDimLE_iff_finset]
  intro 𝒰 h𝒰_open hS_cov
  let F : Finset X := hS.toFinset
  have hex_rad : ∀ x : F, ∃ U ∈ 𝒰, ∃ δ > 0, ball x.1 δ ⊆ U := fun x ↦ by
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp (hS_cov (hS.mem_toFinset.mp x.2))
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (h𝒰_open U hU) x.1 hxU
    exact ⟨U, hU, δ, hδ, hball⟩
  choose U_of hU_mem δ hδ_pos hball_sub using hex_rad
  let D (x : F) : Finset ℝ := insert (δ x) ((F.erase x.1).image fun y ↦ dist x.1 y / 2)
  let r (x : F) : ℝ := (D x).min' (Finset.insert_nonempty _ _)
  have hr_pos : ∀ x : F, 0 < r x := fun x ↦ (Finset.lt_min'_iff _ _).mpr fun t ht ↦ by
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact hδ_pos x
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht'
      exact half_pos (dist_pos.mpr (Finset.ne_of_mem_erase hy).symm)
  have hr_le_δ : ∀ x : F, r x ≤ δ x := fun x ↦ Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hr_le_dist : ∀ x y : F, x ≠ y → r x ≤ dist x.1 y.1 / 2 := fun x y hxy ↦
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨y.1, Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hxy.symm, y.2⟩, rfl⟩))
  refine ⟨range fun x : F ↦ ball x.1 (r x), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩; exact ⟨x.1, r x, hr_pos x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨U_of x, hU_mem x, (ball_subset_ball (hr_le_δ x)).trans (hball_sub x)⟩
  · intro z hzS
    let zF : F := ⟨z, hS.mem_toFinset.mpr hzS⟩
    exact mem_sUnion.mpr ⟨ball z (r zF), ⟨zF, rfl⟩, mem_ball_self (hr_pos zF)⟩
  · intro ℱ hℱ hcard
    obtain ⟨B₁, hB₁, B₂, hB₂, hne⟩ := Finset.one_lt_card.mp hcard
    obtain ⟨x₁, rfl⟩ := hℱ hB₁; obtain ⟨x₂, rfl⟩ := hℱ hB₂
    have hx_ne : x₁ ≠ x₂ := fun h ↦ hne (h ▸ rfl)
    refine eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
    have hz₁ : dist z x₁.1 < r x₁ := mem_ball.mp (mem_iInter₂.mp hz _ hB₁)
    have hz₂ : dist z x₂.1 < r x₂ := mem_ball.mp (mem_iInter₂.mp hz _ hB₂)
    have htri : dist x₁.1 x₂.1 ≤ dist x₁.1 z + dist z x₂.1 := dist_triangle x₁.1 z x₂.1
    have h1 := hr_le_dist x₁ x₂ hx_ne; have h2 := hr_le_dist x₂ x₁ hx_ne.symm
    rw [dist_comm z x₁.1] at hz₁; rw [dist_comm x₂.1 x₁.1] at h2; linarith

/-- Every finite subset $S$ of a metric space $X$ has $\xi_X(S) = 0$. -/
@[simp]
theorem metricCoveringDimSet_eq_zero_of_finite {X : Type*} [MetricSpace X] {S : Set X}
    (hS : S.Finite) : metricCoveringDimSet X S = 0 :=
  nonpos_iff_eq_zero.mp <|
    metricCoveringDimSet_le_nat_iff.mpr (hasBallCoveringDimLE_zero_of_finite hS)

private lemma finite_and_ncard_le_of_hasCoverOrderLE {X ι : Type*} {W : ι → Set X} {n : ℕ}
    (h : HasCoverOrderLE W n) (x : X) :
    {j : ι | x ∈ W j}.Finite ∧ {j : ι | x ∈ W j}.ncard ≤ n + 1 := by
  classical
  have hfin : {j : ι | x ∈ W j}.Finite := by
    by_contra hinf
    obtain ⟨S, hS_sub, hS_card⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 2)
    exact notMem_empty x (h S (by omega) ▸ mem_iInter₂.mpr fun j hj ↦ hS_sub hj)
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  by_contra! hgt
  exact notMem_empty x (h hfin.toFinset hgt ▸ mem_iInter₂.mpr fun j hj ↦ hfin.mem_toFinset.mp hj)

/-- If $S \subseteq X$ satisfies `HasBallCoveringDimLE X S n`, then the subspace $S$ has Lebesgue
covering dimension at most $n$. -/
theorem HasBallCoveringDimLE.hasCoveringDimLE_subtype {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {n : ℕ} (h : HasBallCoveringDimLE X S n) : HasCoveringDimLE S n := by
  intro k U hU_open hU_cov
  choose U' hU'_open hU'_pre using fun i ↦ isOpen_induced_iff.mp (hU_open i)
  have hS_cov : S ⊆ ⋃ i, U' i := fun x hxS ↦ by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hU_cov ▸ mem_univ (⟨x, hxS⟩ : S))
    exact mem_iUnion.mpr ⟨i, by rwa [← hU'_pre i] at hxi⟩
  obtain ⟨𝒲, hB, href, hWcov, hord⟩ := h.exists_ball_refinement_of_indexed hU'_open hS_cov
  choose f hf using fun B : 𝒲 ↦ href B.1 B.2
  have hB_open : ∀ B : 𝒲, IsOpen ((Subtype.val : S → X) ⁻¹' B.1) := fun B ↦
    let ⟨_, _, _, hBr⟩ := hB B.1 B.2; (hBr ▸ isOpen_ball).preimage continuous_subtype_val
  refine ⟨fun i ↦ ⋃ (B : 𝒲) (_ : f B = i), (Subtype.val : S → X) ⁻¹' B.1,
    fun i ↦ isOpen_iUnion fun B ↦ isOpen_iUnion fun _ ↦ hB_open B,
    fun i y hy ↦ ?_, eq_univ_of_forall fun y ↦ ?_, fun y ↦ ?_⟩
  · simp only [mem_iUnion, exists_prop] at hy
    obtain ⟨B, rfl, hyB⟩ := hy; exact hU'_pre (f B) ▸ hf B hyB
  · obtain ⟨B, hBW, hyB⟩ := mem_sUnion.mp (hWcov y.2)
    exact mem_iUnion.mpr ⟨f ⟨B, hBW⟩, mem_iUnion₂.mpr ⟨⟨B, hBW⟩, rfl, hyB⟩⟩
  · obtain ⟨hfin, hle⟩ := finite_and_ncard_le_of_hasCoverOrderLE hord y.1
    have heq : {i : Fin k | y ∈ ⋃ (B : 𝒲) (_ : f B = i), (Subtype.val : S → X) ⁻¹' B.1} =
        f '' {B : 𝒲 | y.1 ∈ B.1} := by
      ext i; simp only [mem_ofPred_eq, mem_iUnion, exists_prop, mem_preimage, mem_image, and_comm]
    exact heq ▸ (Set.ncard_image_le hfin).trans hle

/-- If $X$ has covering dimension by open balls at most $n$, then $X$ has Lebesgue covering
dimension at most $n$. -/
theorem HasBallCoveringDimLE.hasCoveringDimLE {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (h : HasBallCoveringDimLE X univ n) : HasCoveringDimLE X n :=
  ((Homeomorph.Set.univ X).hasCoveringDimLE n).mp h.hasCoveringDimLE_subtype

/-- Any closed subset $S \subseteq X$ of a space satisfying `HasBallCoveringDimLE X univ n`
has Lebesgue covering dimension at most $n$. -/
theorem hasCoveringDimLE_of_isClosed_of_hasBallCoveringDimLE {X : Type*}
    [PseudoMetricSpace X] {S : Set X} (hS : IsClosed S) {n : ℕ}
    (hX : HasBallCoveringDimLE X univ n) : HasCoveringDimLE S n :=
  (hasBallCoveringDimLE_of_isClosed_subset hS (subset_univ S) hX).hasCoveringDimLE_subtype

variable (X : Type*) [PseudoMetricSpace X] in
/-- For every subset $S \subseteq X$, the subspace Lebesgue covering dimension lower bounds
$\xi_X(S)$. -/
theorem coveringDim_le_metricCoveringDimSet (S : Set X) :
    coveringDim S ≤ (metricCoveringDimSet X S : WithBot ℕ∞) := by
  cases hd : metricCoveringDimSet X S using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    exact coveringDim_le_iff.mpr (metricCoveringDimSet_le_nat_iff.mp hd.le).hasCoveringDimLE_subtype

variable (X : Type*) [PseudoMetricSpace X] in
/-- The Lebesgue covering dimension of $X$ lower bounds its metric covering dimension $\xi_X$. -/
theorem coveringDim_le_metricCoveringDim :
    coveringDim X ≤ (metricCoveringDim X : WithBot ℕ∞) := by
  rw [← (Homeomorph.Set.univ X).coveringDim_congr, metricCoveringDim_def]
  exact coveringDim_le_metricCoveringDimSet X univ

end FiniteSetsAndLebesgueBound

section RealMetricCoveringDim

/-- Lower bound $\xi_{\mathbb{R}} \ge 1$ deduced from $\dim \mathbb{R} = 1$. -/
theorem one_le_metricCoveringDim_real : 1 ≤ metricCoveringDim ℝ := by
  have h := coveringDim_le_metricCoveringDim ℝ
  rw [coveringDim_real] at h
  exact WithBot.coe_le_coe.mp h

private lemma exists_ball_eq_of_isOpen_isPreconnected_isBounded {C : Set ℝ}
    (hC_ne : C.Nonempty) (hC_open : IsOpen C) (hC_conn : IsPreconnected C)
    (hC_bdd : IsBounded C) : ∃ x : ℝ, ∃ r > 0, C = ball x r := by
  let a := sInf C; let b := sSup C
  have hbelow : BddBelow C := hC_bdd.bddBelow
  have habove : BddAbove C := hC_bdd.bddAbove
  have ha_notMem : a ∉ C := fun haC ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hC_open a haC
    have hmem : a - ε / 2 ∈ C := hball <| by
      rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    linarith [csInf_le hbelow hmem]
  have hb_notMem : b ∉ C := fun hbC ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hC_open b hbC
    have hmem : b + ε / 2 ∈ C := hball <| by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    linarith [le_csSup habove hmem]
  have hC_sub : C ⊆ Ioo a b := fun x hx ↦
    ⟨lt_of_le_of_ne (csInf_le hbelow hx) fun h ↦ ha_notMem (h ▸ hx),
     lt_of_le_of_ne (le_csSup habove hx) fun h ↦ hb_notMem (h ▸ hx)⟩
  have ⟨y₀, hy₀⟩ := hC_ne
  have hab : a < b := (hC_sub hy₀).1.trans (hC_sub hy₀).2
  have hIoo_sub : Ioo a b ⊆ C := fun x ⟨hax, hxb⟩ ↦ by
    obtain ⟨u, huC, hux⟩ := exists_lt_of_csInf_lt hC_ne hax
    obtain ⟨v, hvC, hxv⟩ := exists_lt_of_lt_csSup hC_ne hxb
    exact hC_conn.ordConnected.out huC hvC ⟨hux.le, hxv.le⟩
  refine ⟨(a + b) / 2, (b - a) / 2, by linarith, ?_⟩
  rw [Subset.antisymm hC_sub hIoo_sub, Real.ball_eq_Ioo]; congr 1 <;> ring

/-- The real line has covering dimension by open balls at most $1$. -/
theorem hasBallCoveringDimLE_real_one : HasBallCoveringDimLE ℝ univ 1 := by
  rw [hasBallCoveringDimLE_iff_finset]
  intro 𝒰 h𝒰_open h𝒰_cov
  choose U_of hU_mem hxU using fun x : ℝ ↦ mem_sUnion.mp (h𝒰_cov (mem_univ x))
  let G : ℝ → Set ℝ := fun x ↦ U_of x ∩ ball x 1
  have hGo : ∀ x : ℝ, IsOpen (G x) := fun x ↦ (h𝒰_open (U_of x) (hU_mem x)).inter isOpen_ball
  have hGcov : (⋃ x : ℝ, G x) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, hxU x, mem_ball_self zero_lt_one⟩
  obtain ⟨s, hs_cnt, hs_eq⟩ := isOpen_iUnion_countable G hGo
  rw [hGcov] at hs_eq
  have hs_ne : s.Nonempty := by
    obtain ⟨x, hx, -⟩ := mem_iUnion₂.mp (hs_eq ▸ mem_univ (0 : ℝ)); exact ⟨x, hx⟩
  obtain ⟨f, rfl⟩ := hs_cnt.exists_eq_range hs_ne
  have hGf_cov : (⋃ r : ℕ, G (f r)) = univ := by simpa [biUnion_range] using hs_eq
  obtain ⟨H, hHo, hHcov, hH_lf, hHG⟩ := precise_refinement (fun r : ℕ ↦ G (f r))
    (fun r ↦ hGo (f r)) hGf_cov
  obtain ⟨V, hV_lf, hVo, hVH, hVcov, hVcard⟩ :=
    hH_lf.exists_open_shrinking_of_hasCoveringDimLT hHo hHcov hasCoveringDimLE_real_one
  let 𝒲 : Set (Set ℝ) := {C : Set ℝ | ∃ r : ℕ, ∃ y ∈ V r, C = connectedComponentIn (V r) y}
  refine ⟨𝒲, ?_, ?_, ?_, ?_⟩
  · rintro C ⟨r, y, hyV, rfl⟩
    exact exists_ball_eq_of_isOpen_isPreconnected_isBounded ⟨y, mem_connectedComponentIn hyV⟩
      (hVo r).connectedComponentIn isPreconnected_connectedComponentIn
      (isBounded_ball.subset (((connectedComponentIn_subset (V r) y).trans (hVH r)).trans
        ((hHG r).trans inter_subset_right)))
  · rintro C ⟨r, y, -, rfl⟩
    exact ⟨U_of (f r), hU_mem (f r),
      ((connectedComponentIn_subset (V r) y).trans (hVH r)).trans ((hHG r).trans inter_subset_left)⟩
  · intro x _
    obtain ⟨r, hxr⟩ := mem_iUnion.mp (hVcov ▸ mem_univ x)
    exact mem_sUnion.mpr ⟨connectedComponentIn (V r) x, ⟨r, x, hxr, rfl⟩,
      mem_connectedComponentIn hxr⟩
  · intro ℱ hℱ hcard
    refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    let R : Set ℕ := {r : ℕ | x ∈ V r}
    have hR_fin : R.Finite := hV_lf.point_finite x
    let g : ℕ → Set ℝ := fun r ↦ connectedComponentIn (V r) x
    have hsub : (ℱ : Set (Set ℝ)) ⊆ g '' R := fun C hCℱ ↦ by
      obtain ⟨r, y, -, rfl⟩ := hℱ hCℱ
      have hxC : x ∈ connectedComponentIn (V r) y := mem_iInter₂.mp hx _ hCℱ
      exact ⟨r, connectedComponentIn_subset (V r) y hxC, (connectedComponentIn_eq hxC).symm⟩
    have hle : ℱ.card ≤ 2 := calc
      ℱ.card = (ℱ : Set (Set ℝ)).ncard := (Set.ncard_coe_finset ℱ).symm
      _ ≤ (g '' R).ncard := Set.ncard_le_ncard hsub (hR_fin.image g)
      _ ≤ R.ncard := Set.ncard_image_le hR_fin
      _ ≤ 2 := hVcard x
    omega

/-- The metric covering dimension of the real line is $\xi_{\mathbb{R}} = 1$. -/
@[simp, grind =]
theorem metricCoveringDim_real : metricCoveringDim ℝ = 1 :=
  le_antisymm (metricCoveringDim_le_nat_iff.mpr hasBallCoveringDimLE_real_one)
    one_le_metricCoveringDim_real

/-- Every nondegenerate closed interval $[a, b] \subseteq \mathbb{R}$ ($a < b$) has metric covering
dimension $\xi_{\mathbb{R}}([a, b]) = 1$. -/
theorem metricCoveringDimSet_Icc_of_lt {a b : ℝ} (hab : a < b) :
    metricCoveringDimSet ℝ (Icc a b) = 1 := by
  refine le_antisymm
    ((metricCoveringDimSet_le_of_isClosed isClosed_Icc).trans_eq metricCoveringDim_real) ?_
  have h := coveringDim_le_metricCoveringDimSet ℝ (Icc a b)
  rw [coveringDim_Icc_of_lt hab] at h
  exact WithBot.coe_le_coe.mp h

end RealMetricCoveringDim

/-! ### Support-dimension filtration, stratification, and empirical measures -/

section SupportDimFiltrationAndStrata
variable (X : Type*) [PseudoMetricSpace X] [MeasurableSpace X]

/-- The support-dimension subspace $\Omega_n(X) = \{\mu \in P(X) \mid \xi_X(\mathrm{supp}\,\mu)
\le n\}$ of Borel probability measures whose support has metric covering dimension at most $n$. -/
def supportDimSubspace (n : ℕ) : Set (ProbabilityMeasure X) :=
  {μ : ProbabilityMeasure X | metricCoveringDimSet X ((μ : Measure X).support) ≤ n}

/-- Definitional formula for `supportDimSubspace`. -/
theorem supportDimSubspace_def (n : ℕ) :
    supportDimSubspace X n =
      {μ : ProbabilityMeasure X | metricCoveringDimSet X ((μ : Measure X).support) ≤ n} := rfl

/-- Extended-index support-dimension filtration $\Omega_d(X)$ ($d \in \mathbb{N}_\infty$),
matching $\Omega_n(X)$ on finite $n \in \mathbb{N}$ and $\Omega_\infty(X) = P(X)$ at $\top$. -/
def supportDimSubspaceENat : ℕ∞ → Set (ProbabilityMeasure X)
  | (n : ℕ) => supportDimSubspace X n
  | ⊤ => univ

/-- Definitional formula for `supportDimSubspaceENat`. -/
theorem supportDimSubspaceENat_def (d : ℕ∞) :
    supportDimSubspaceENat X d =
      match d with | (n : ℕ) => supportDimSubspace X n | ⊤ => univ := rfl

/-- The support-dimension stratification $P_d(X) \subseteq P(X)$ ($d \in \mathbb{N}_\infty$), with
$P_0(X) := \Omega_0(X)$, $P_{n+1}(X) := \Omega_{n+1}(X) \setminus \Omega_n(X)$ for $n \in
\mathbb{N}$, and $P_\infty(X) := P(X) \setminus \bigcup_{n=0}^\infty \Omega_n(X)$. -/
def supportDimStratum : ℕ∞ → Set (ProbabilityMeasure X)
  | (n : ℕ) =>
    match n with
    | 0 => supportDimSubspace X 0
    | m + 1 => supportDimSubspace X (m + 1) \ supportDimSubspace X m
  | ⊤ => univ \ ⋃ n : ℕ, supportDimSubspace X n

/-- Definitional formula for `supportDimStratum`. -/
theorem supportDimStratum_def (d : ℕ∞) :
    supportDimStratum X d =
      match d with
      | (n : ℕ) =>
        match n with
        | 0 => supportDimSubspace X 0
        | m + 1 => supportDimSubspace X (m + 1) \ supportDimSubspace X m
      | ⊤ => univ \ ⋃ n : ℕ, supportDimSubspace X n := rfl

end SupportDimFiltrationAndStrata

section SupportDimAPI
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

@[simp, grind =]
theorem mem_supportDimSubspace_iff {n : ℕ} {μ : ProbabilityMeasure X} :
    μ ∈ supportDimSubspace X n ↔ metricCoveringDimSet X ((μ : Measure X).support) ≤ n := Iff.rfl

@[simp, grind =]
theorem supportDimSubspaceENat_coe (n : ℕ) :
    supportDimSubspaceENat X (n : ℕ∞) = supportDimSubspace X n := rfl

@[simp]
theorem supportDimSubspaceENat_zero : supportDimSubspaceENat X 0 = supportDimSubspace X 0 := rfl

@[simp, grind =]
theorem supportDimSubspaceENat_top : supportDimSubspaceENat X ⊤ = univ := rfl

/-- Characterization of membership in `supportDimSubspaceENat X d` for $d \in \mathbb{N}_\infty$. -/
@[grind =]
theorem mem_supportDimSubspaceENat_iff {d : ℕ∞} {μ : ProbabilityMeasure X} :
    μ ∈ supportDimSubspaceENat X d ↔ metricCoveringDimSet X ((μ : Measure X).support) ≤ d := by
  cases d using ENat.recTopCoe <;> simp

/-- Monotonicity of the filtration $\Omega_m(X) \subseteq \Omega_n(X)$ for $m \le n$. -/
theorem supportDimSubspace_mono {m n : ℕ} (hmn : m ≤ n) :
    supportDimSubspace X m ⊆ supportDimSubspace X n := fun _ hμ ↦
  mem_supportDimSubspace_iff.mpr ((mem_supportDimSubspace_iff.mp hμ).trans (Nat.cast_le.mpr hmn))

/-- Monotonicity of the extended filtration $\Omega_{d_1}(X) \subseteq \Omega_{d_2}(X)$ for
$d_1 \le d_2$. -/
theorem supportDimSubspaceENat_mono {d₁ d₂ : ℕ∞} (hd : d₁ ≤ d₂) :
    supportDimSubspaceENat X d₁ ⊆ supportDimSubspaceENat X d₂ :=
  fun _ hμ ↦ mem_supportDimSubspaceENat_iff.mpr ((mem_supportDimSubspaceENat_iff.mp hμ).trans hd)

/-- At $d = 0$, $P_0(X) = \Omega_0(X)$. -/
theorem supportDimStratum_zero : supportDimStratum X 0 = supportDimSubspace X 0 := rfl

/-- For $n \in \mathbb{N}$, $P_{n+1}(X) = \Omega_{n+1}(X) \setminus \Omega_n(X)$. -/
theorem supportDimStratum_natCast_succ (n : ℕ) :
    supportDimStratum X ((n + 1 : ℕ) : ℕ∞) =
      supportDimSubspace X (n + 1) \ supportDimSubspace X n := rfl

/-- At $d = \top$, $P_\infty(X) = P(X) \setminus \bigcup_{n=0}^\infty \Omega_n(X)$. -/
theorem supportDimStratum_top :
    supportDimStratum X ⊤ = univ \ ⋃ n : ℕ, supportDimSubspace X n := rfl

/-- A probability measure $\mu$ lies in the stratum $P_d(X)$ if and only if
$\xi_X(\mathrm{supp}\,\mu) = d$. -/
@[simp, grind =]
theorem mem_supportDimStratum_iff {d : ℕ∞} {μ : ProbabilityMeasure X} :
    μ ∈ supportDimStratum X d ↔ metricCoveringDimSet X ((μ : Measure X).support) = d := by
  cases d using ENat.recTopCoe with
  | top =>
    simp only [supportDimStratum_top, Set.mem_sdiff, mem_univ, mem_iUnion,
      mem_supportDimSubspace_iff, true_and, not_exists]
    cases hk : metricCoveringDimSet X ((μ : Measure X).support) using ENat.recTopCoe with
    | top => simp
    | coe m => exact ⟨fun h ↦ (h m le_rfl).elim, fun h ↦ absurd h (ENat.natCast_ne_top m)⟩
  | coe n =>
    cases n with
    | zero =>
      simp only [Nat.cast_zero, supportDimStratum_zero, mem_supportDimSubspace_iff,
        nonpos_iff_eq_zero]
    | succ m =>
      change μ ∈ supportDimSubspace X (m + 1) \ supportDimSubspace X m ↔ _
      simp only [Set.mem_sdiff, mem_supportDimSubspace_iff]
      cases hk : metricCoveringDimSet X ((μ : Measure X).support) using ENat.recTopCoe with
      | top =>
        exact ⟨fun h ↦ absurd h.1 (ENat.natCast_lt_top (m + 1)).not_ge,
          fun h ↦ absurd h.symm (ENat.natCast_ne_top (m + 1))⟩
      | coe k => simp only [Nat.cast_le, Nat.cast_inj]; omega

/-- Distinct support-dimension strata $P_{d_1}(X)$ and $P_{d_2}(X)$ are disjoint. -/
theorem disjoint_supportDimStratum {d₁ d₂ : ℕ∞} (hne : d₁ ≠ d₂) :
    Disjoint (supportDimStratum X d₁) (supportDimStratum X d₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_supportDimStratum_iff.mp h₁).symm.trans (mem_supportDimStratum_iff.mp h₂))

variable (X) in
/-- The family of strata $(P_d(X))_{d \in \mathbb{N}_\infty}$ is pairwise disjoint. -/
theorem pairwise_disjoint_supportDimStratum : Pairwise (Disjoint on supportDimStratum X) :=
  fun _ _ hne ↦ disjoint_supportDimStratum hne

variable (X) in
/-- The strata $(P_d(X))_{d \in \mathbb{N}_\infty}$ cover the entire probability space $P(X)$. -/
@[simp]
theorem iUnion_supportDimStratum : (⋃ d : ℕ∞, supportDimStratum X d) = univ :=
  eq_univ_of_forall fun μ ↦
    mem_iUnion.mpr ⟨metricCoveringDimSet X ((μ : Measure X).support),
      mem_supportDimStratum_iff.mpr rfl⟩

/-- Every stratum $P_d(X)$ with $d > \xi_X$ is empty, so the stratification is finite whenever
$\xi_X < \infty$. -/
theorem supportDimStratum_eq_empty_of_lt {d : ℕ∞} (h : metricCoveringDim X < d) :
    supportDimStratum X d = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hμ ↦
    not_le_of_gt h
      ((mem_supportDimStratum_iff.mp hμ) ▸
        metricCoveringDimSet_le_of_isClosed Measure.isClosed_support)

/-- When $\xi_X \le n$, every Borel probability measure on $X$ belongs to $\Omega_n(X)$, so
$\Omega_n(X) = P(X)$. -/
theorem supportDimSubspace_eq_univ_of_metricCoveringDim_le {n : ℕ}
    (h : metricCoveringDim X ≤ n) : supportDimSubspace X n = univ :=
  eq_univ_of_forall fun _ ↦
    mem_supportDimSubspace_iff.mpr
      ((metricCoveringDimSet_le_of_isClosed Measure.isClosed_support).trans h)

end SupportDimAPI

section EmpiricalMeasures

variable (X : Type*) [MeasurableSpace X] in
/-- The set $E(X) \subseteq P(X)$ of finitely supported (empirical) probability measures
$\sum_{i=0}^n w_i \delta_{x_i}$ with $w_i > 0$ and $\sum_{i=0}^n w_i = 1$. -/
def empiricalMeasures : Set (ProbabilityMeasure X) :=
  {μ : ProbabilityMeasure X | ∃ (n : ℕ) (x : Fin (n + 1) → X) (w : Fin (n + 1) → ℝ),
    (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
    (μ : Measure X) = ∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)}

variable (X : Type*) [MeasurableSpace X] in
/-- Definitional formula for `empiricalMeasures`. -/
theorem empiricalMeasures_def :
    empiricalMeasures X =
      {μ : ProbabilityMeasure X | ∃ (n : ℕ) (x : Fin (n + 1) → X) (w : Fin (n + 1) → ℝ),
        (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
        (μ : Measure X) = ∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)} := rfl

@[simp, grind =]
theorem mem_empiricalMeasures_iff {X : Type*} [MeasurableSpace X] {μ : ProbabilityMeasure X} :
    μ ∈ empiricalMeasures X ↔
      ∃ (n : ℕ) (x : Fin (n + 1) → X) (w : Fin (n + 1) → ℝ),
        (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
        (μ : Measure X) = ∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i) := Iff.rfl

/-- A finite nonnegative-weight combination of Dirac atoms whose weights sum to $1$ is a
probability measure. -/
theorem isProbabilityMeasure_sum_ofReal_smul_dirac {X ι : Type*} [Fintype ι] [MeasurableSpace X]
    (x : ι → X) {w : ι → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    IsProbabilityMeasure (∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)) := by
  refine ⟨?_⟩
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp only [_root_.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw_nn i, hw_sum, ENNReal.ofReal_one]

/-- Bundles a finite positive-weight convex combination of Dirac atoms as a `ProbabilityMeasure`. -/
noncomputable def mkEmpiricalMeasure {X : Type*} [MeasurableSpace X] {n : ℕ}
    (x : Fin (n + 1) → X) (w : Fin (n + 1) → ℝ) (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) : ProbabilityMeasure X :=
  ⟨∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i),
    isProbabilityMeasure_sum_ofReal_smul_dirac x (fun i ↦ (hw_pos i).le) hw_sum⟩

/-- Definitional formula for `mkEmpiricalMeasure`. -/
theorem mkEmpiricalMeasure_def {X : Type*} [MeasurableSpace X] {n : ℕ}
    (x : Fin (n + 1) → X) (w : Fin (n + 1) → ℝ) (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) :
    mkEmpiricalMeasure x w hw_pos hw_sum =
      ⟨∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i),
        isProbabilityMeasure_sum_ofReal_smul_dirac x (fun i ↦ (hw_pos i).le) hw_sum⟩ := rfl

@[simp, grind =]
theorem toMeasure_mkEmpiricalMeasure {X : Type*} [MeasurableSpace X] {n : ℕ}
    (x : Fin (n + 1) → X) (w : Fin (n + 1) → ℝ) (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) :
    (mkEmpiricalMeasure x w hw_pos hw_sum : Measure X) =
      ∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i) := rfl

/-- Every `mkEmpiricalMeasure` belongs to $E(X)$. -/
theorem mkEmpiricalMeasure_mem_empiricalMeasures {X : Type*} [MeasurableSpace X] {n : ℕ}
    (x : Fin (n + 1) → X) (w : Fin (n + 1) → ℝ) (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) :
    mkEmpiricalMeasure x w hw_pos hw_sum ∈ empiricalMeasures X :=
  ⟨n, x, w, hw_pos, hw_sum, rfl⟩

/-- Every Dirac probability measure $\delta_x$ belongs to $E(X)$. -/
theorem diracProba_mem_empiricalMeasures {X : Type*} [MeasurableSpace X] (x : X) :
    diracProba x ∈ empiricalMeasures X :=
  ⟨0, fun _ ↦ x, fun _ ↦ 1, fun _ ↦ zero_lt_one, by simp, by simp [diracProba]⟩

/-- On a $T_1$ space with measurable open sets, the topological support of any finite weighted
combination of Dirac atoms lies in the range of its anchor points. -/
theorem support_subset_range_of_eq_sum_dirac {X ι : Type*} [Fintype ι] [TopologicalSpace X]
    [T1Space X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {x : ι → X}
    {w : ι → ℝ} (hμ : μ = ∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)) :
    μ.support ⊆ range x := by
  subst hμ
  refine Measure.support_subset_of_isClosed (finite_range x).isClosed ?_
  rw [mem_ae_iff, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [_root_.smul_apply, smul_eq_mul,
    Measure.dirac_apply' (x i) (finite_range x).isClosed.isOpen_compl.measurableSet,
    indicator_of_notMem (by simp), mul_zero]

/-- On a $T_1$ space with measurable open sets, the topological support of a positive-weight finite
combination of Dirac atoms equals the range of its anchor points. -/
theorem support_sum_ofReal_smul_dirac {X ι : Type*} [Fintype ι] [TopologicalSpace X] [T1Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (x : ι → X) {w : ι → ℝ}
    (hw_pos : ∀ i, 0 < w i) :
    (∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)).support = range x := by
  refine Subset.antisymm (support_subset_range_of_eq_sum_dirac rfl) ?_
  rintro _ ⟨i, rfl⟩
  rw [Measure.support_eq_forall_isOpen]
  intro U hxU _
  have hpos : (0 : ℝ≥0∞) < (ENNReal.ofReal (w i) • Measure.dirac (x i)) U := by
    simp [Measure.dirac_apply_of_mem hxU, hw_pos i]
  refine hpos.trans_le ?_
  rw [FunLike.coe_sum, Finset.sum_apply]
  exact Finset.single_le_sum (f := fun j ↦ (ENNReal.ofReal (w j) • Measure.dirac (x j)) U)
    (fun _ _ ↦ bot_le) (Finset.mem_univ i)

/-- Every empirical measure $\mu \in E(X)$ on a $T_1$ space with measurable open sets has finite
topological support. -/
theorem finite_support_of_mem_empiricalMeasures {X : Type*} [TopologicalSpace X] [T1Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : ProbabilityMeasure X}
    (hμ : μ ∈ empiricalMeasures X) : ((μ : Measure X).support).Finite := by
  obtain ⟨n, x, w, -, -, h_eq⟩ := hμ
  exact (finite_range x).subset (support_subset_range_of_eq_sum_dirac h_eq)

variable (X : Type*) [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- Every finitely supported empirical measure has $0$-dimensional support:
$E(X) \subseteq \Omega_0(X)$. -/
theorem empiricalMeasures_subset_supportDimSubspace_zero :
    empiricalMeasures X ⊆ supportDimSubspace X 0 := fun _ hμ ↦
  mem_supportDimSubspace_iff.mpr <|
    (metricCoveringDimSet_eq_zero_of_finite (finite_support_of_mem_empiricalMeasures hμ)).le

variable (X : Type*) [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- Equivalently, $E(X) \subseteq P_0(X)$. -/
theorem empiricalMeasures_subset_supportDimStratum_zero :
    empiricalMeasures X ⊆ supportDimStratum X 0 :=
  supportDimStratum_zero (X := X) ▸ empiricalMeasures_subset_supportDimSubspace_zero X

end EmpiricalMeasures

section Benchmarks

/-- Concrete $2$-atom empirical probability measure $\frac{1}{3}\delta_0 + \frac{2}{3}\delta_1$ on
$\mathbb{R}$. -/
noncomputable def twoAtomEmpiricalReal : ProbabilityMeasure ℝ :=
  mkEmpiricalMeasure (![(0 : ℝ), 1] : Fin 2 → ℝ) (![(1 / 3 : ℝ), 2 / 3] : Fin 2 → ℝ)
    (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_two]; ring)

/-- Definitional formula for `twoAtomEmpiricalReal`. -/
theorem twoAtomEmpiricalReal_def :
    twoAtomEmpiricalReal =
      mkEmpiricalMeasure (![(0 : ℝ), 1] : Fin 2 → ℝ) (![(1 / 3 : ℝ), 2 / 3] : Fin 2 → ℝ)
        (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_two]; ring) := rfl

/-- Underlying measure of `twoAtomEmpiricalReal`. -/
theorem toMeasure_twoAtomEmpiricalReal :
    (twoAtomEmpiricalReal : Measure ℝ) =
      ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac 0 +
        ENNReal.ofReal (2 / 3 : ℝ) • Measure.dirac 1 := by
  simp [twoAtomEmpiricalReal, Fin.sum_univ_two]

/-- Positive benchmark: $\frac{1}{3}\delta_0 + \frac{2}{3}\delta_1 \in E(\mathbb{R})$. -/
theorem twoAtomEmpiricalReal_mem_empiricalMeasures :
    twoAtomEmpiricalReal ∈ empiricalMeasures ℝ :=
  mkEmpiricalMeasure_mem_empiricalMeasures _ _ _ _

/-- Topological support of `twoAtomEmpiricalReal` is $\{0, 1\}$. -/
@[simp]
theorem support_twoAtomEmpiricalReal :
    (twoAtomEmpiricalReal : Measure ℝ).support = {0, 1} := by
  rw [twoAtomEmpiricalReal_def, toMeasure_mkEmpiricalMeasure,
    support_sum_ofReal_smul_dirac _ (fun i : Fin 2 ↦ by fin_cases i <;> norm_num)]
  ext x; simp [or_comm]

/-- Positive benchmark: $\frac{1}{3}\delta_0 + \frac{2}{3}\delta_1 \in P_0(\mathbb{R})$. -/
theorem twoAtomEmpiricalReal_mem_supportDimStratum_zero :
    twoAtomEmpiricalReal ∈ supportDimStratum ℝ 0 :=
  empiricalMeasures_subset_supportDimStratum_zero ℝ twoAtomEmpiricalReal_mem_empiricalMeasures

/-- Continuous uniform probability measure on $[0, 1] \subseteq \mathbb{R}$, defined as Lebesgue
measure restricted to $[0, 1]$. -/
noncomputable def uniformIccZeroOne : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Icc (0 : ℝ) 1),
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩⟩

/-- Definitional formula for `uniformIccZeroOne`. -/
theorem uniformIccZeroOne_def :
    uniformIccZeroOne =
      ⟨volume.restrict (Icc (0 : ℝ) 1),
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩⟩ := rfl

@[simp, grind =]
theorem toMeasure_uniformIccZeroOne :
    (uniformIccZeroOne : Measure ℝ) = volume.restrict (Icc (0 : ℝ) 1) := rfl

/-- The topological support of the uniform probability measure on $[0, 1]$ is $[0, 1]$. -/
theorem support_uniformIccZeroOne :
    (uniformIccZeroOne : Measure ℝ).support = Icc (0 : ℝ) 1 := by
  rw [toMeasure_uniformIccZeroOne]
  refine Subset.antisymm
    (Measure.support_restrict_subset.trans (inter_subset_left.trans_eq isClosed_Icc.closure_eq)) ?_
  refine (closure_Ioo (zero_ne_one' ℝ)).symm.trans_subset
    (closure_minimal ?_ Measure.isClosed_support)
  calc Ioo (0 : ℝ) 1 = interior (Icc (0 : ℝ) 1) ∩ (volume : Measure ℝ).support := by
        rw [interior_Icc, Measure.support_eq_univ, inter_univ]
    _ ⊆ (volume.restrict (Icc (0 : ℝ) 1)).support := Measure.interior_inter_support

/-- Continuous intended-domain benchmark: the uniform probability measure on $[0, 1]$ inhabits the
$1$-dimensional stratum $P_1(\mathbb{R})$. -/
theorem uniformIccZeroOne_mem_supportDimStratum_one :
    uniformIccZeroOne ∈ supportDimStratum ℝ 1 := by
  rw [mem_supportDimStratum_iff, support_uniformIccZeroOne]
  exact metricCoveringDimSet_Icc_of_lt zero_lt_one

/-- Negative benchmark separating strata: the uniform probability measure on $[0, 1]$ does not
belong to $\Omega_0(\mathbb{R})$. -/
theorem uniformIccZeroOne_notMem_supportDimSubspace_zero :
    uniformIccZeroOne ∉ supportDimSubspace ℝ 0 := by
  rw [mem_supportDimSubspace_iff, support_uniformIccZeroOne,
    metricCoveringDimSet_Icc_of_lt zero_lt_one]
  norm_num

end Benchmarks
end Papers.arxiv_2605_09916
