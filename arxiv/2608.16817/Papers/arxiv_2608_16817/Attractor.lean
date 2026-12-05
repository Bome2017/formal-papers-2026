module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "The Moran--Hutchinson
   formula in semimetric spaces", arXiv:2608.16817, https://arxiv.org/abs/2608.16817v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.SemimetricDimension
public import Mathlib.Topology.Sets.Compacts

/-!
# Hausdorff Semimetric and Attractor Existence for Semimetric Iterated Function Systems

This module formalizes Section 2 of Kazuki Okamura, *The Moran--Hutchinson formula in semimetric
spaces* (`arXiv:2608.16817v1`):
- The Hausdorff semimetric $d_H$ on nonempty compact subsets `TopologicalSpace.NonemptyCompacts X`
  of a complete, regular, normal semimetric space $(X, c)$, together with completeness,
  regularity, and normality of $d_H$.
- The Hutchinson operator $F(A) = \bigcup_{j=1}^\ell f_j(A)$ and pointwise supremum comparison
  function $\phi = \max_j \phi_j$.
- Existence and uniqueness of the compact attractor $K = \bigcup_{j=1}^\ell f_j(K)$ for a finite
  system of right-continuous $\phi_j$-contractions via the Bessenyei–Páles fixed-point theorem
  (`Papers.arxiv_2608_16817.attractor_existsUnique`).
-/

public section

open Filter Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_16817

/-! ### Hausdorff semimetric on nonempty compact sets and attractor existence (Section 2) -/

section HausdorffSemimetric

variable {X : Type*}

/-- The Hausdorff semimetric $d_H(A, B)$ between subsets $A, B \subseteq X$ with respect to a
semimetric $c : X \to X \to \mathbb{R}$, defined as the infimum of $\varepsilon > 0$ such that
$A \subseteq \bigcup_{y \in B} B_c(y, \varepsilon)$ and
$B \subseteq \bigcup_{x \in A} B_c(x, \varepsilon)$. -/
noncomputable def hausdorffSemimetric (c : X → X → ℝ) (A B : Set X) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ (∀ x ∈ A, ∃ y ∈ B, c x y < ε) ∧ (∀ y ∈ B, ∃ x ∈ A, c y x < ε)}

/-- Equational unfolding of `hausdorffSemimetric`. -/
theorem hausdorffSemimetric_def (c : X → X → ℝ) (A B : Set X) :
    hausdorffSemimetric c A B =
      sInf {ε : ℝ | 0 < ε ∧ (∀ x ∈ A, ∃ y ∈ B, c x y < ε) ∧ (∀ y ∈ B, ∃ x ∈ A, c y x < ε)} := by
  rfl

/-- Symmetry of `hausdorffSemimetric`. -/
theorem hausdorffSemimetric_comm (c : X → X → ℝ) (A B : Set X) :
    hausdorffSemimetric c A B = hausdorffSemimetric c B A := by
  simp only [hausdorffSemimetric_def]; congr 1; ext ε; simp only [mem_ofPred_eq]; tauto

/-- Nonnegativity of `hausdorffSemimetric`. -/
theorem hausdorffSemimetric_nonneg (c : X → X → ℝ) (A B : Set X) :
    0 ≤ hausdorffSemimetric c A B :=
  Real.sInf_nonneg fun _ hε ↦ hε.1.le

/-- Self-distance vanishes for `hausdorffSemimetric` on any semimetric space. -/
theorem hausdorffSemimetric_self {c : X → X → ℝ} (hc : IsSemimetric c) (A : Set X) :
    hausdorffSemimetric c A A = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (hausdorffSemimetric_nonneg c A A)
  rw [zero_add]
  exact csInf_le ⟨0, fun _ (h : 0 < _ ∧ _ ∧ _) ↦ h.1.le⟩
    ⟨hε, fun x hx ↦ ⟨x, hx, by simpa [hc.self x] using hε⟩,
      fun x hx ↦ ⟨x, hx, by simpa [hc.self x] using hε⟩⟩

/-- In a regular normal semimetric space, the witness set for `hausdorffSemimetric` between two
nonempty compact sets is nonempty. -/
theorem hausdorffSemimetric_set_nonempty {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) {A B : @NonemptyCompacts X (semimetricTopology c)} :
    {ε : ℝ | 0 < ε ∧ (∀ x ∈ (A : Set X), ∃ y ∈ (B : Set X), c x y < ε) ∧
      (∀ y ∈ (B : Set X), ∃ x ∈ (A : Set X), c y x < ε)}.Nonempty := by
  let _ : TopologicalSpace X := semimetricTopology c
  have hdiam_lt : semimetricDiam c ((A : Set X) ∪ (B : Set X)) < ⊤ :=
    semimetricDiam_lt_top_of_isCompact hc hnorm (A.isCompact.union B.isCompact)
  let M : ℝ := (semimetricDiam c ((A : Set X) ∪ (B : Set X))).toReal + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨y₀, hy₀⟩ := B.nonempty; obtain ⟨x₀, hx₀⟩ := A.nonempty
  have hlt_of : ∀ {u v : X}, u ∈ (A : Set X) ∪ (B : Set X) → v ∈ (A : Set X) ∪ (B : Set X) →
      c u v < M := fun hu hv ↦ (ENNReal.ofReal_lt_ofReal_iff hM_pos).mp <|
    (ofReal_le_semimetricDiam hu hv).trans_lt <| by
      rw [← ENNReal.ofReal_toReal hdiam_lt.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr (lt_add_one _)
  exact ⟨M, hM_pos, fun x hx ↦ ⟨y₀, hy₀, hlt_of (Or.inl hx) (Or.inr hy₀)⟩,
    fun y hy ↦ ⟨x₀, hx₀, hlt_of (Or.inr hy) (Or.inl hx₀)⟩⟩

/-- Strict upper bound characterization for `hausdorffSemimetric` on nonempty compact sets. -/
theorem hausdorffSemimetric_lt_iff {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c)
    {A B : @NonemptyCompacts X (semimetricTopology c)} {r : ℝ} (_hr : 0 < r) :
    hausdorffSemimetric c A B < r ↔
      ∃ ε > 0, ε < r ∧ (∀ x ∈ (A : Set X), ∃ y ∈ (B : Set X), c x y < ε) ∧
        (∀ y ∈ (B : Set X), ∃ x ∈ (A : Set X), c y x < ε) := by
  have hbdd : BddBelow {ε : ℝ | 0 < ε ∧ (∀ x ∈ (A : Set X), ∃ y ∈ (B : Set X), c x y < ε) ∧
      (∀ y ∈ (B : Set X), ∃ x ∈ (A : Set X), c y x < ε)} := ⟨0, fun _ h ↦ h.1.le⟩
  rw [hausdorffSemimetric_def, csInf_lt_iff hbdd (hausdorffSemimetric_set_nonempty hc hnorm)]
  exact ⟨fun ⟨ε, ⟨hε0, hAB, hBA⟩, hεr⟩ ↦ ⟨ε, hε0, hεr, hAB, hBA⟩,
    fun ⟨ε, hε0, hεr, hAB, hBA⟩ ↦ ⟨ε, ⟨hε0, hAB, hBA⟩, hεr⟩⟩

/-- Upper bound for `hausdorffSemimetric` from an explicit `ε > 0` witness. -/
theorem hausdorffSemimetric_le_of_witness {c : X → X → ℝ} {A B : Set X} {ε : ℝ} (hε : 0 < ε)
    (hAB : ∀ x ∈ A, ∃ y ∈ B, c x y < ε) (hBA : ∀ y ∈ B, ∃ x ∈ A, c y x < ε) :
    hausdorffSemimetric c A B ≤ ε :=
  csInf_le ⟨0, fun _ (h : 0 < _ ∧ _ ∧ _) ↦ h.1.le⟩ ⟨hε, hAB, hBA⟩

/-- On `@TopologicalSpace.NonemptyCompacts X (semimetricTopology c)`, `hausdorffSemimetric c` is a
semimetric whenever `c` is regular and normal. -/
theorem isSemimetric_hausdorffSemimetric {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) :
    IsSemimetric (fun A B : @NonemptyCompacts X (semimetricTopology c) ↦
      hausdorffSemimetric c A B) := by
  let _ : TopologicalSpace X := semimetricTopology c
  refine isSemimetric_iff.mpr ⟨fun A B ↦ hausdorffSemimetric_nonneg c A B, fun A B ↦ ?_,
    fun A B ↦ hausdorffSemimetric_comm c A B⟩
  refine ⟨fun h0 ↦ ?_, fun hEq ↦ hEq ▸ hausdorffSemimetric_self hc.isSemimetric A⟩
  have hsub : ∀ {U V : NonemptyCompacts X}, hausdorffSemimetric c U V = 0 →
      (U : Set X) ⊆ (V : Set X) := by
    intro U V hUV x hx
    have hseq : ∀ n : ℕ, ∃ y ∈ (V : Set X), c x y < 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hlt : hausdorffSemimetric c U V < 1 / ((n : ℝ) + 1) := by simpa [hUV] using hpos
      obtain ⟨ε, _, hε_lt, hUV', _⟩ := (hausdorffSemimetric_lt_iff hc hnorm hpos).mp hlt
      obtain ⟨y, hyV, hxy⟩ := hUV' x hx
      exact ⟨y, hyV, hxy.trans hε_lt⟩
    choose y hyV hxy using hseq
    obtain ⟨z, hzV, φ, hφ_mono, hφ_tend⟩ :=
      ((isCompact_semimetricTopology_iff_isSeqCompact hc).mp V.isCompact) hyV
    rw [tendsto_semimetricTopology_iff hc] at hφ_tend
    have hxz : c x z = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (hc.isSemimetric.nonneg x z)
      rw [zero_add]
      obtain ⟨δ, hδ, htri⟩ := (isRegularSemimetric_iff.mp hc).2 ε hε
      obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ n ≥ N₁, c x (y (φ n)) < δ := by
        obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / δ)
        refine ⟨N₁, fun n hn ↦ (hxy (φ n)).trans ?_⟩
        have h1 : 1 / δ < (φ n : ℝ) + 1 := by
          linarith [show (N₁ : ℝ) ≤ (φ n : ℝ) from Nat.cast_le.mpr (hn.trans (hφ_mono.id_le n))]
        rw [div_lt_iff₀ (by positivity)] at h1 ⊢; linarith
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hφ_tend.eventually (Iio_mem_nhds hδ))
      let N := max N₁ N₂
      exact (htri x (y (φ N)) z (hN₁ N (le_max_left _ _))
        (by rw [hc.isSemimetric.comm]; exact hN₂ N (le_max_right _ _))).le
    exact hc.isSemimetric.eq_of_eq_zero hxz ▸ hzV
  exact NonemptyCompacts.ext
    (Subset.antisymm (hsub h0) (hsub (by rwa [hausdorffSemimetric_comm])))

/-- On `NonemptyCompacts X`, `hausdorffSemimetric c` is a regular semimetric whenever `c` is
regular and normal (Bessenyei–Pénzes 2022). -/
theorem isRegularSemimetric_hausdorffSemimetric {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) :
    IsRegularSemimetric (fun A B : @NonemptyCompacts X (semimetricTopology c) ↦
      hausdorffSemimetric c A B) := by
  refine isRegularSemimetric_iff.mpr ⟨isSemimetric_hausdorffSemimetric hc hnorm, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, htri⟩ := (isRegularSemimetric_iff.mp hc).2 (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun A B C hAB hBC ↦ ?_⟩
  obtain ⟨ε₁, _, hε₁, hAB', hBA'⟩ := (hausdorffSemimetric_lt_iff hc hnorm hδ).mp hAB
  obtain ⟨ε₂, _, hε₂, hBC', hCB'⟩ := (hausdorffSemimetric_lt_iff hc hnorm hδ).mp hBC
  have hle : hausdorffSemimetric c A C ≤ ε / 2 := by
    refine hausdorffSemimetric_le_of_witness (half_pos hε) (fun x hxA ↦ ?_) (fun z hzC ↦ ?_)
    · obtain ⟨y, hyB, hxy⟩ := hAB' x hxA; obtain ⟨z, hzC, hyz⟩ := hBC' y hyB
      exact ⟨z, hzC, htri x y z (hxy.trans hε₁) (hyz.trans hε₂)⟩
    · obtain ⟨y, hyB, hzy⟩ := hCB' z hzC; obtain ⟨x, hxA, hyx⟩ := hBA' y hyB
      exact ⟨x, hxA, htri z y x (hzy.trans hε₂) (hyx.trans hε₁)⟩
  linarith

/-- On `NonemptyCompacts X`, `hausdorffSemimetric c` is normal whenever `c` is regular and normal.
-/
theorem isNormalSemimetric_hausdorffSemimetric {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) :
    IsNormalSemimetric (fun A B : @NonemptyCompacts X (semimetricTopology c) ↦
      hausdorffSemimetric c A B) := by
  intro r₁ r₂; rw [semimetricTriangleModulus_def]
  let R₁ : ℝ := max r₁ 0 + 1
  let R₂ : ℝ := max r₂ 0 + 1
  have hR₁ : 0 < R₁ := by dsimp [R₁]; linarith [le_max_right r₁ 0]
  have hR₂ : 0 < R₂ := by dsimp [R₂]; linarith [le_max_right r₂ 0]
  have hmod_lt : semimetricTriangleModulus c R₁ R₂ < ⊤ := hnorm R₁ R₂
  let M : ℝ := (semimetricTriangleModulus c R₁ R₂).toReal + 1
  have hM : 0 < M := by positivity
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top : ENNReal.ofReal M < ⊤)
  refine iSup_le fun A ↦ iSup_le fun B ↦ iSup_le fun C ↦ iSup_le fun hAB ↦ iSup_le fun hBC ↦ ?_
  obtain ⟨ε₁, _, hε₁, hAB1, hBA1⟩ := (hausdorffSemimetric_lt_iff hc hnorm hR₁).mp
    (hAB.trans_lt ((le_max_left r₁ 0).trans_lt (lt_add_one _)))
  obtain ⟨ε₂, _, hε₂, hBC2, hCB2⟩ := (hausdorffSemimetric_lt_iff hc hnorm hR₂).mp
    (hBC.trans_lt ((le_max_left r₂ 0).trans_lt (lt_add_one _)))
  refine ENNReal.ofReal_le_ofReal <|
    hausdorffSemimetric_le_of_witness hM (fun x hxA ↦ ?_) (fun z hzC ↦ ?_)
  · obtain ⟨y, hyB, hxy⟩ := hAB1 x hxA; obtain ⟨z, hzC, hyz⟩ := hBC2 y hyB
    refine ⟨z, hzC, (ENNReal.ofReal_lt_ofReal_iff hM).mp <|
      (ofReal_le_semimetricTriangleModulus (hxy.trans hε₁).le (hyz.trans hε₂).le).trans_lt ?_⟩
    rw [← ENNReal.ofReal_toReal hmod_lt.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hM).mpr (lt_add_one _)
  · obtain ⟨y, hyB, hzy⟩ := hCB2 z hzC; obtain ⟨x, hxA, hyx⟩ := hBA1 y hyB
    refine ⟨x, hxA, (ENNReal.ofReal_lt_ofReal_iff hM).mp <|
      (ofReal_le_semimetricTriangleModulus (hzy.trans hε₂).le (hyx.trans hε₁).le).trans_lt ?_⟩
    rw [semimetricTriangleModulus_symm hc.isSemimetric.comm R₂ R₁,
      ← ENNReal.ofReal_toReal hmod_lt.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hM).mpr (lt_add_one _)

/-- Completeness of `NonemptyCompacts X` equipped with `hausdorffSemimetric c` when `(X, c)` is a
complete regular normal semimetric space. -/
theorem isSemimetricComplete_hausdorffSemimetric {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) (hcomp : IsSemimetricComplete c) :
    IsSemimetricComplete (fun A B : @NonemptyCompacts X (semimetricTopology c) ↦
      hausdorffSemimetric c A B) := by
  let _ : TopologicalSpace X := semimetricTopology c
  let dH := fun A B : NonemptyCompacts X ↦ hausdorffSemimetric c A B
  rw [isSemimetricComplete_iff]
  intro K hK_cauchy
  rw [isSemimetricCauchy_iff] at hK_cauchy
  let L : Set X := ⋂ N : ℕ, closure (⋃ n ≥ N, (K n : Set X))
  have hL_closed : IsClosed L := isClosed_iInter fun _ ↦ isClosed_closure
  have hL_mem_iff :
      ∀ x : X, x ∈ L ↔ ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, ∃ y ∈ (K n : Set X), c x y < ε := by
    intro x
    simp only [L, mem_iInter, mem_closure_semimetricTopology_iff_seq hc, mem_iUnion]
    constructor
    · intro hx ε hε N
      obtain ⟨u, hu_mem, hu_tend⟩ := hx N
      obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (hu_tend.eventually (Iio_mem_nhds hε))
      obtain ⟨n, hn, hy⟩ := hu_mem m
      exact ⟨n, hn, u m, hy, by rw [hc.isSemimetric.comm]; exact hm m le_rfl⟩
    · intro h N
      have hseq : ∀ k : ℕ, ∃ n ≥ N, ∃ y ∈ (K n : Set X), c x y < 1 / ((k : ℝ) + 1) :=
        fun k ↦ h (1 / ((k : ℝ) + 1)) (by positivity) N
      choose idx hidx u hu_mem hxu using hseq
      refine ⟨u, fun k ↦ ⟨idx k, hidx k, hu_mem k⟩, ?_⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
      refine ⟨M, fun k hk ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hc.isSemimetric.nonneg (u k) x),
        hc.isSemimetric.comm]
      refine (hxu k).trans ?_
      have h1 : 1 / ε < (k : ℝ) + 1 := by
        have hle : (M : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      rw [div_lt_iff₀ (by positivity)] at h1 ⊢
      linarith
  have happrox : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ x₀ ∈ (K m : Set X), ∃ xLim ∈ L, c x₀ xLim < ε := by
    intro ε hε
    obtain ⟨δ', hδ', htri'⟩ := (isRegularSemimetric_iff.mp hc).2 ε hε
    have hstep_exists : ∀ r > 0, ∃ δ > 0, δ < r / 2 ∧
        ∀ a b d : X, c a b < δ → c b d < δ → c a d < r := by
      intro r hr
      obtain ⟨δ₀, hδ₀, htri₀⟩ := (isRegularSemimetric_iff.mp hc).2 r hr
      refine ⟨min δ₀ (r / 4), lt_min hδ₀ (by positivity),
        (min_le_right _ _).trans_lt (by linarith), fun a b d hab hbd ↦
        htri₀ a b d (hab.trans_le (min_le_left _ _)) (hbd.trans_le (min_le_left _ _))⟩
    let stepAux : ℕ → {r : ℝ // 0 < r} := Nat.rec ⟨δ', hδ'⟩ fun _ prev ↦
      ⟨(hstep_exists prev.1 prev.2).choose, (hstep_exists prev.1 prev.2).choose_spec.1⟩
    let δ : ℕ → ℝ := fun k ↦ (stepAux k).1
    have hδ_pos : ∀ k, 0 < δ k := fun k ↦ (stepAux k).2
    have hδ_half : ∀ k, δ (k + 1) < δ k / 2 := fun k ↦
      (hstep_exists (stepAux k).1 (stepAux k).2).choose_spec.2.1
    have hδ_tri : ∀ k (a b d : X), c a b < δ (k + 1) → c b d < δ (k + 1) → c a d < δ k :=
      fun k ↦ (hstep_exists (stepAux k).1 (stepAux k).2).choose_spec.2.2
    have hδ_tend : Tendsto δ atTop (𝓝 0) := by
      have hbound : ∀ k : ℕ, δ k ≤ δ' * (1 / 2 : ℝ) ^ k := by
        intro k
        induction k with
        | zero => simp [δ, stepAux]
        | succ k ih =>
          calc δ (k + 1) ≤ δ k / 2 := (hδ_half k).le
            _ ≤ (δ' * (1 / 2 : ℝ) ^ k) / 2 := by linarith
            _ = δ' * (1 / 2 : ℝ) ^ (k + 1) := by ring
      refine squeeze_zero (fun k ↦ (hδ_pos k).le) hbound ?_
      have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using hpow.const_mul δ'
    have hN_exists : ∀ k : ℕ, ∃ M : ℕ, ∀ p q : ℕ, M ≤ p → M ≤ q → dH (K p) (K q) < δ (k + 1) :=
      fun k ↦ hK_cauchy (δ (k + 1)) (hδ_pos (k + 1))
    let Nseq : ℕ → ℕ := Nat.rec (hN_exists 0).choose fun k prev ↦
      max (prev + 1) (hN_exists (k + 1)).choose
    have hN_mono : StrictMono Nseq := strictMono_nat_of_lt_succ fun k ↦ by
      dsimp [Nseq]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hN_cauchy : ∀ k p q : ℕ, Nseq k ≤ p → Nseq k ≤ q → dH (K p) (K q) < δ (k + 1) := by
      intro k p q hp hq
      cases k with
      | zero => exact (hN_exists 0).choose_spec p q hp hq
      | succ k =>
        exact (hN_exists (k + 1)).choose_spec p q
          ((le_max_right _ _).trans hp) ((le_max_right _ _).trans hq)
    refine ⟨Nseq 0, fun m hm x₀ hx₀ ↦ ?_⟩
    let idx : ℕ → ℕ := fun k ↦ max m (Nseq k)
    have hstep_pt : ∀ k (x : X), x ∈ (K (idx k) : Set X) →
        ∃ y ∈ (K (idx (k + 1)) : Set X), c x y < δ (k + 1) := by
      intro k x hx
      have hle1 : Nseq k ≤ idx k := le_max_right _ _
      have hle2 : Nseq k ≤ idx (k + 1) :=
        (hN_mono.monotone (Nat.le_succ k)).trans (le_max_right _ _)
      have hd_lt : dH (K (idx k)) (K (idx (k + 1))) < δ (k + 1) :=
        hN_cauchy k (idx k) (idx (k + 1)) hle1 hle2
      obtain ⟨ε', _, hε'_lt, hcov, _⟩ :=
        (hausdorffSemimetric_lt_iff hc hnorm (hδ_pos (k + 1))).mp hd_lt
      obtain ⟨y, hy, hxy⟩ := hcov x hx
      exact ⟨y, hy, hxy.trans hε'_lt⟩
    have hx₀' : x₀ ∈ (K (idx 0) : Set X) := by
      have : idx 0 = m := max_eq_left hm
      rwa [this]
    let xSeqAux : (k : ℕ) → {x : X // x ∈ (K (idx k) : Set X)} :=
      Nat.rec ⟨x₀, hx₀'⟩ fun k prev ↦
        ⟨(hstep_pt k prev.1 prev.2).choose, (hstep_pt k prev.1 prev.2).choose_spec.1⟩
    let xSeq : ℕ → X := fun k ↦ (xSeqAux k).1
    have hxSeq_mem : ∀ k, xSeq k ∈ (K (idx k) : Set X) := fun k ↦ (xSeqAux k).2
    have hxSeq_step : ∀ k, c (xSeq k) (xSeq (k + 1)) < δ (k + 1) := fun k ↦
      (hstep_pt k (xSeqAux k).1 (xSeqAux k).2).choose_spec.2
    have hxSeq_tail : ∀ d k : ℕ, c (xSeq k) (xSeq (k + d)) < δ k := by
      intro d
      induction d with
      | zero => intro k; simpa [hc.isSemimetric.self (xSeq k)] using hδ_pos k
      | succ d ih =>
        intro k
        have h_next : c (xSeq (k + 1)) (xSeq (k + 1 + d)) < δ (k + 1) := ih (k + 1)
        have h_eq : k + (d + 1) = k + 1 + d := by omega
        rw [h_eq]
        exact hδ_tri k (xSeq k) (xSeq (k + 1)) (xSeq (k + 1 + d)) (hxSeq_step k) h_next
    have hxSeq_cauchy : IsSemimetricCauchy c xSeq := by
      rw [isSemimetricCauchy_iff]
      intro η hη
      obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hδ_tend.eventually (Iio_mem_nhds hη))
      refine ⟨K₀, fun p q hp hq ↦ ?_⟩
      wlog hpq : p ≤ q generalizing p q
      · rw [hc.isSemimetric.comm]
        exact this q p hq hp (le_of_not_ge hpq)
      obtain ⟨d, rfl⟩ : ∃ d, q = p + d := ⟨q - p, by omega⟩
      exact (hxSeq_tail d p).trans (hK₀ p hp)
    obtain ⟨xLim, hxLim_tend⟩ := (isSemimetricComplete_iff.mp hcomp) xSeq hxSeq_cauchy
    have hxLim_L : xLim ∈ L := by
      rw [hL_mem_iff]
      intro η hη N
      obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (hxLim_tend.eventually (Iio_mem_nhds hη))
      let k := max K₁ N
      have hidx_ge : N ≤ idx k :=
        (le_max_right K₁ N).trans ((hN_mono.id_le k).trans (le_max_right _ _))
      have hdist : c xLim (xSeq k) < η := hK₁ k (le_max_left K₁ N)
      exact ⟨idx k, hidx_ge, xSeq k, hxSeq_mem k, hdist⟩
    have hx₀_xLim : c x₀ xLim < ε := by
      obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp (hxLim_tend.eventually (Iio_mem_nhds hδ'))
      have h0k : c x₀ (xSeq K₂) < δ' := by
        simpa [xSeq, xSeqAux, δ, stepAux] using hxSeq_tail K₂ 0
      have hkLim : c (xSeq K₂) xLim < δ' := by
        rw [hc.isSemimetric.comm]
        exact hK₂ K₂ le_rfl
      exact htri' x₀ (xSeq K₂) xLim h0k hkLim
    exact ⟨xLim, hxLim_L, hx₀_xLim⟩
  have hL_tb : IsSemimetricTotallyBounded c L := by
    rw [isSemimetricTotallyBounded_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, htri₁⟩ := (isRegularSemimetric_iff.mp hc).2 ε hε
    obtain ⟨δ₂, hδ₂, htri₂⟩ := (isRegularSemimetric_iff.mp hc).2 δ₁ hδ₁
    obtain ⟨δ₃, hδ₃, htri₃⟩ := (isRegularSemimetric_iff.mp hc).2 δ₂ hδ₂
    obtain ⟨N₁, hN₁⟩ := happrox δ₃ hδ₃
    obtain ⟨N₂, hN₂⟩ := hK_cauchy δ₃ hδ₃
    let N := max N₁ N₂
    have hKN_tb : IsSemimetricTotallyBounded c (K N : Set X) :=
      ((isCompact_iff_isClosed_and_isSemimetricTotallyBounded hc hcomp).mp (K N).isCompact).2
    obtain ⟨s, hs_mem, hs_cov⟩ := isSemimetricTotallyBounded_iff.mp hKN_tb δ₃ hδ₃
    have hs_approx : ∀ w : X, w ∈ s → ∃ w' ∈ L, c w w' < δ₃ :=
      fun w hws ↦ hN₁ N (le_max_left _ _) w (hs_mem w hws)
    choose g hgL hwg using hs_approx
    classical
    refine ⟨s.attach.image (fun w ↦ g w.1 w.2), ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨⟨w, hws⟩, _, rfl⟩
      exact hgL w hws
    · intro x hxL
      obtain ⟨n, hn, y, hyKn, hxy⟩ := (hL_mem_iff x).mp hxL δ₃ hδ₃ N
      obtain ⟨ε', _, hε'_lt, hKnKN, _⟩ := (hausdorffSemimetric_lt_iff hc hnorm hδ₃).mp
        (hN₂ ((le_max_right N₁ N₂).trans hn) (le_max_right N₁ N₂))
      obtain ⟨z, hzKN, hyz⟩ := hKnKN y hyKn
      obtain ⟨w, hws, hzw_ball⟩ := mem_iUnion₂.mp (hs_cov hzKN)
      have hzw : c z w < δ₃ := by
        rw [hc.isSemimetric.comm]
        exact mem_semimetricBall_iff.mp hzw_ball
      have hxz : c x z < δ₂ := htri₃ x y z hxy (hyz.trans hε'_lt)
      have hzw' : c z (g w hws) < δ₂ := htri₃ z w (g w hws) hzw (hwg w hws)
      have hxw' : c x (g w hws) < δ₁ := htri₂ x z (g w hws) hxz hzw'
      have hw'x : c (g w hws) x < ε :=
        htri₁ (g w hws) (g w hws) x
          (by simpa [hc.isSemimetric.self _] using hδ₁)
          (by rwa [hc.isSemimetric.comm])
      refine mem_iUnion₂.mpr ⟨g w hws,
        Finset.mem_image.mpr ⟨⟨w, hws⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
      exact mem_semimetricBall_iff.mpr hw'x
  have hL_compact : IsCompact L :=
    (isCompact_iff_isClosed_and_isSemimetricTotallyBounded hc hcomp).mpr ⟨hL_closed, hL_tb⟩
  obtain ⟨N₀, hN₀⟩ := happrox 1 zero_lt_one
  obtain ⟨y₀, hy₀⟩ := (K N₀).nonempty
  obtain ⟨z₀, hz₀L, _⟩ := hN₀ N₀ le_rfl y₀ hy₀
  let L_cpt : NonemptyCompacts X := ⟨⟨L, hL_compact⟩, ⟨z₀, hz₀L⟩⟩
  refine ⟨L_cpt, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, htri⟩ := (isRegularSemimetric_iff.mp hc).2 (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := happrox (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hK_cauchy δ hδ
  refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hausdorffSemimetric_nonneg c L_cpt (K m)),
    hausdorffSemimetric_comm]
  have hle : dH (K m) L_cpt ≤ ε / 2 := by
    refine hausdorffSemimetric_le_of_witness (half_pos hε)
      (fun x hxKm ↦ hN₁ m ((le_max_left N₁ N₂).trans hm) x hxKm) (fun x hxL ↦ ?_)
    obtain ⟨n, hn, z, hzKn, hxz⟩ := (hL_mem_iff x).mp hxL δ hδ (max N₁ N₂)
    have hnm : dH (K n) (K m) < δ :=
      hN₂ ((le_max_right N₁ N₂).trans hn) ((le_max_right N₁ N₂).trans hm)
    obtain ⟨ε', _, hε'_lt, hKnKm, _⟩ := (hausdorffSemimetric_lt_iff hc hnorm hδ).mp hnm
    obtain ⟨y, hyKm, hzy⟩ := hKnKm z hzKn
    exact ⟨y, hyKm, htri x z y hxz (hzy.trans hε'_lt)⟩
  linarith

/-- Image of a nonempty compact set under a right-continuous $\phi$-contraction satisfies
$d_H(f(A), f(B)) \le \phi(d_H(A, B))$. -/
theorem hausdorffSemimetric_image_le {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) {φ : ℝ → ℝ} (hφ : IsRightContinuousComparisonFunction φ)
    {f : X → X} (hf : IsSemimetricPhiContraction c φ f)
    (A B : @NonemptyCompacts X (semimetricTopology c)) :
    hausdorffSemimetric c
      (@NonemptyCompacts.map X X (semimetricTopology c) (semimetricTopology c)
        f (hf.continuous hc.isSemimetric) A)
      (@NonemptyCompacts.map X X (semimetricTopology c) (semimetricTopology c)
        f (hf.continuous hc.isSemimetric) B) ≤
      φ (hausdorffSemimetric c A B) := by
  let _ : TopologicalSpace X := semimetricTopology c
  let d := hausdorffSemimetric c A B
  have hd_nonneg : 0 ≤ d := hausdorffSemimetric_nonneg c A B
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨δ, hδ, hφ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hφ.2 d hd_nonneg) η hη
  have hd_lt : d < d + δ := lt_add_of_pos_right d hδ
  obtain ⟨ε, hε0, hε_lt, hAB, hBA⟩ :=
    (hausdorffSemimetric_lt_iff hc hnorm (by positivity)).mp hd_lt
  have hφε : φ ε < φ d + η := by
    have hmem : ε ∈ Ici d := hausdorffSemimetric_le_of_witness hε0 hAB hBA
    have hdist : dist ε d < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmem)]
      linarith
    have h1 := hφ_lt hmem hdist
    rw [Real.dist_eq] at h1
    linarith [le_abs_self (φ ε - φ d)]
  have hφ_pos : 0 < φ d + η := add_pos_of_nonneg_of_pos (hφ.1.apply_nonneg hd_nonneg) hη
  refine hausdorffSemimetric_le_of_witness hφ_pos (fun x' hx' ↦ ?_) (fun y' hy' ↦ ?_)
  · obtain ⟨x, hxA, rfl⟩ := hx'
    obtain ⟨y, hyB, hxy⟩ := hAB x hxA
    refine ⟨f y, ⟨y, hyB, rfl⟩, ?_⟩
    calc c (f x) (f y) ≤ φ (c x y) := hf.2 x y
      _ ≤ φ ε := hφ.1.monotoneOn (hc.isSemimetric.nonneg x y) hε0.le hxy.le
      _ < φ d + η := hφε
  · obtain ⟨y, hyB, rfl⟩ := hy'
    obtain ⟨x, hxA, hyx⟩ := hBA y hyB
    refine ⟨f x, ⟨x, hxA, rfl⟩, ?_⟩
    calc c (f y) (f x) ≤ φ (c y x) := hf.2 y x
      _ ≤ φ ε := hφ.1.monotoneOn (hc.isSemimetric.nonneg y x) hε0.le hyx.le
      _ < φ d + η := hφε

/-- Binary union bound for `hausdorffSemimetric` on `NonemptyCompacts X`. -/
theorem hausdorffSemimetric_sup_le {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c)
    (A₁ A₂ B₁ B₂ : @NonemptyCompacts X (semimetricTopology c)) :
    hausdorffSemimetric c ((A₁ ⊔ A₂ : @NonemptyCompacts X (semimetricTopology c)) : Set X)
      ((B₁ ⊔ B₂ : @NonemptyCompacts X (semimetricTopology c)) : Set X) ≤
      max (hausdorffSemimetric c A₁ B₁) (hausdorffSemimetric c A₂ B₂) := by
  let _ : TopologicalSpace X := semimetricTopology c
  let M := max (hausdorffSemimetric c A₁ B₁) (hausdorffSemimetric c A₂ B₂)
  have hM_nonneg : 0 ≤ M := le_max_of_le_left (hausdorffSemimetric_nonneg c A₁ B₁)
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have h1 : hausdorffSemimetric c A₁ B₁ < M + η :=
    lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_right M hη)
  have h2 : hausdorffSemimetric c A₂ B₂ < M + η :=
    lt_of_le_of_lt (le_max_right _ _) (lt_add_of_pos_right M hη)
  obtain ⟨ε₁, _, hε₁, hAB₁, hBA₁⟩ := (hausdorffSemimetric_lt_iff hc hnorm (by positivity)).mp h1
  obtain ⟨ε₂, _, hε₂, hAB₂, hBA₂⟩ := (hausdorffSemimetric_lt_iff hc hnorm (by positivity)).mp h2
  refine hausdorffSemimetric_le_of_witness (by positivity) (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · rcases hx with hx₁ | hx₂
    · obtain ⟨y, hyB₁, hxy⟩ := hAB₁ x hx₁
      exact ⟨y, Or.inl hyB₁, hxy.trans hε₁⟩
    · obtain ⟨y, hyB₂, hxy⟩ := hAB₂ x hx₂
      exact ⟨y, Or.inr hyB₂, hxy.trans hε₂⟩
  · rcases hy with hy₁ | hy₂
    · obtain ⟨x, hxA₁, hyx⟩ := hBA₁ y hy₁
      exact ⟨x, Or.inl hxA₁, hyx.trans hε₁⟩
    · obtain ⟨x, hxA₂, hyx⟩ := hBA₂ y hy₂
      exact ⟨x, Or.inr hxA₂, hyx.trans hε₂⟩

/-- Finite supremum bound for `hausdorffSemimetric` on `NonemptyCompacts X`. -/
theorem hausdorffSemimetric_finsetSup_le {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (F G : ι → @NonemptyCompacts X (semimetricTopology c)) :
    hausdorffSemimetric c ((s.sup' hs F : @NonemptyCompacts X (semimetricTopology c)) : Set X)
      ((s.sup' hs G : @NonemptyCompacts X (semimetricTopology c)) : Set X) ≤
      s.sup' hs (fun j ↦ hausdorffSemimetric c (F j) (G j)) := by
  let _ : TopologicalSpace X := semimetricTopology c
  induction s using Finset.cons_induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a t ha ih =>
    by_cases ht : t.Nonempty
    · rw [Finset.sup'_cons ht, Finset.sup'_cons ht, Finset.sup'_cons ht]
      exact (hausdorffSemimetric_sup_le hc hnorm (F a) (t.sup' ht F) (G a) (t.sup' ht G)).trans
        (max_le_max_left _ (ih ht))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simp

/-- Underlying set of a finite supremum in `NonemptyCompacts X`. -/
private theorem coe_finsetSup_nonemptyCompacts {c : X → X → ℝ} {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty)
    (F : ι → @NonemptyCompacts X (semimetricTopology c)) :
    ((s.sup' hs F : @NonemptyCompacts X (semimetricTopology c)) : Set X) =
      ⋃ j ∈ s, (F j : Set X) := by
  let _ : TopologicalSpace X := semimetricTopology c
  induction s using Finset.cons_induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a t ha ih =>
    by_cases ht : t.Nonempty
    · rw [Finset.sup'_cons ht, NonemptyCompacts.coe_sup, ih ht]
      change (F a : Set X) ∪ ⋃ j ∈ (t : Set ι), (F j : Set X) =
        ⋃ j ∈ (Finset.cons a t ha : Set ι), (F j : Set X)
      rw [Finset.coe_cons, biUnion_insert]
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simp

/-- The Hutchinson operator $F(A) = \bigcup_{j=1}^\ell f_j(A)$ on `NonemptyCompacts X`. -/
def hutchinsonOperator {c : X → X → ℝ} (hc : IsRegularSemimetric c) {ℓ : ℕ} [NeZero ℓ]
    (f : Fin ℓ → X → X) {φ : Fin ℓ → ℝ → ℝ}
    (hf : ∀ j, IsSemimetricPhiContraction c (φ j) (f j))
    (A : @NonemptyCompacts X (semimetricTopology c)) :
    @NonemptyCompacts X (semimetricTopology c) :=
  Finset.univ.sup' Finset.univ_nonempty fun j : Fin ℓ ↦
    @NonemptyCompacts.map X X (semimetricTopology c) (semimetricTopology c)
      (f j) ((hf j).continuous hc.isSemimetric) A

/-- Equational unfolding of `hutchinsonOperator`. -/
theorem hutchinsonOperator_def {c : X → X → ℝ} (hc : IsRegularSemimetric c) {ℓ : ℕ} [NeZero ℓ]
    (f : Fin ℓ → X → X) {φ : Fin ℓ → ℝ → ℝ}
    (hf : ∀ j, IsSemimetricPhiContraction c (φ j) (f j))
    (A : @NonemptyCompacts X (semimetricTopology c)) :
    hutchinsonOperator hc f hf A =
      Finset.univ.sup' Finset.univ_nonempty fun j : Fin ℓ ↦
        @NonemptyCompacts.map X X (semimetricTopology c) (semimetricTopology c)
          (f j) ((hf j).continuous hc.isSemimetric) A := by
  rfl

/-- Coercion of `hutchinsonOperator` to `Set X`. -/
@[simp]
theorem coe_hutchinsonOperator {c : X → X → ℝ} (hc : IsRegularSemimetric c) {ℓ : ℕ} [NeZero ℓ]
    (f : Fin ℓ → X → X) {φ : Fin ℓ → ℝ → ℝ}
    (hf : ∀ j, IsSemimetricPhiContraction c (φ j) (f j))
    (A : @NonemptyCompacts X (semimetricTopology c)) :
    (hutchinsonOperator hc f hf A : Set X) = ⋃ j : Fin ℓ, f j '' (A : Set X) := by
  let _ : TopologicalSpace X := semimetricTopology c
  rw [hutchinsonOperator_def, coe_finsetSup_nonemptyCompacts]
  simp

/-- Pointwise supremum comparison function $\phi(t) = \max_{j} \phi_j(t)$. -/
def supComparisonFunction {ℓ : ℕ} [NeZero ℓ] (φ : Fin ℓ → ℝ → ℝ) (t : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : Fin ℓ ↦ φ j t

/-- Unapplied equational unfolding of `supComparisonFunction`. -/
theorem supComparisonFunction_def {ℓ : ℕ} [NeZero ℓ] (φ : Fin ℓ → ℝ → ℝ) :
    supComparisonFunction φ = fun t ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : Fin ℓ ↦ φ j t := by
  rfl

/-- Pointwise evaluation of `supComparisonFunction`. -/
@[simp]
theorem supComparisonFunction_apply {ℓ : ℕ} [NeZero ℓ] (φ : Fin ℓ → ℝ → ℝ) (t : ℝ) :
    supComparisonFunction φ t = Finset.univ.sup' Finset.univ_nonempty fun j : Fin ℓ ↦ φ j t := by
  rfl

/-- `supComparisonFunction` is a right-continuous comparison function. -/
theorem isRightContinuousComparisonFunction_supComparisonFunction {ℓ : ℕ} [NeZero ℓ]
    {φ : Fin ℓ → ℝ → ℝ} (hφ : ∀ j, IsRightContinuousComparisonFunction (φ j)) :
    IsRightContinuousComparisonFunction (supComparisonFunction φ) :=
  isRightContinuousComparisonFunction_sup hφ

/-- The Hutchinson operator is a $\phi$-contraction on `(NonemptyCompacts X, d_H)` for
$\phi = \max_j \phi_j$. -/
theorem hutchinsonOperator_isSemimetricPhiContraction {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) (hnorm : IsNormalSemimetric c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {φ : Fin ℓ → ℝ → ℝ}
    (hφ : ∀ j, IsRightContinuousComparisonFunction (φ j))
    (hf : ∀ j, IsSemimetricPhiContraction c (φ j) (f j)) :
    IsSemimetricPhiContraction
      (fun A B : @NonemptyCompacts X (semimetricTopology c) ↦ hausdorffSemimetric c A B)
      (supComparisonFunction φ) (hutchinsonOperator hc f hf) := by
  refine isSemimetricPhiContraction_iff.mpr
    ⟨(isRightContinuousComparisonFunction_supComparisonFunction hφ).isComparisonFunction,
      fun A B ↦ ?_⟩
  rw [hutchinsonOperator_def, hutchinsonOperator_def, supComparisonFunction_apply]
  refine (hausdorffSemimetric_finsetSup_le hc hnorm Finset.univ Finset.univ_nonempty _ _).trans ?_
  refine Finset.sup'_le _ _ fun j hj ↦ ?_
  exact (hausdorffSemimetric_image_le hc hnorm (hφ j) (hf j) A B).trans
    (Finset.le_sup' (fun i : Fin ℓ ↦ φ i (hausdorffSemimetric c A B)) hj)

/-- Every finite family $\{f_j\}_{j=1}^\ell$ ($\ell \ge 1$) of right-continuous
$\phi_j$-contractions on a complete, regular, normal semimetric space $(X, c)$ admits a unique
nonempty compact attractor $K \in \mathcal{K}(X)$ satisfying $K = \bigcup_{j=1}^\ell f_j(K)$
(Kocsis–Páles 2022; Bessenyei–Pénzes 2022). -/
theorem attractor_existsUnique {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) (hcomp : IsSemimetricComplete c) [Nonempty X]
    {ℓ : ℕ} [NeZero ℓ] {f : Fin ℓ → X → X} {φ : Fin ℓ → ℝ → ℝ}
    (hφ : ∀ j, IsRightContinuousComparisonFunction (φ j))
    (hf : ∀ j, IsSemimetricPhiContraction c (φ j) (f j)) :
    ∃! K : @NonemptyCompacts X (semimetricTopology c),
      (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X) := by
  let _ : TopologicalSpace X := semimetricTopology c
  have hfix : ∃! K : NonemptyCompacts X, Function.IsFixedPt (hutchinsonOperator hc f hf) K :=
    existsUnique_fixedPt_of_isSemimetricPhiContraction
      (isRegularSemimetric_hausdorffSemimetric hc hnorm)
      (isSemimetricComplete_hausdorffSemimetric hc hnorm hcomp)
      (hutchinsonOperator_isSemimetricPhiContraction hc hnorm hφ hf)
  obtain ⟨K, hK_fix, hK_uniq⟩ := hfix
  have heq_iff : ∀ L : NonemptyCompacts X,
      Function.IsFixedPt (hutchinsonOperator hc f hf) L ↔
        (L : Set X) = ⋃ j : Fin ℓ, f j '' (L : Set X) := by
    intro L
    constructor
    · intro hL
      have hset : (hutchinsonOperator hc f hf L : Set X) = (L : Set X) :=
        congrArg SetLike.coe hL
      rw [coe_hutchinsonOperator] at hset
      exact hset.symm
    · intro hL
      refine NonemptyCompacts.ext ?_
      rw [coe_hutchinsonOperator]
      exact hL.symm
  exact ⟨K, (heq_iff K).mp hK_fix, fun L hL ↦ hK_uniq L ((heq_iff L).mpr hL)⟩

end HausdorffSemimetric

end Papers.arxiv_2608_16817
