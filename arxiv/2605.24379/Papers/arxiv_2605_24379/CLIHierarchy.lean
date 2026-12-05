module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyun Ding, Xu Wang, "On the complexity
   of extensions of non-archimedean Polish groups admitting a compatible complete left-invariant
   metric", arXiv:2605.24379, https://arxiv.org/abs/2605.24379. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24379.GroupOrbitTree

/-!
# The $\alpha$-CLI and $\mathrm{L}$-$\alpha$-CLI Complexity Hierarchies

This module defines in Lean with standard axioms the Ding–Wang ordinal rank $\mathrm{rank}(G)$
(`cliRank`) of a non-archimedean CLI Polish group and the transfinite complexity classes
$\alpha$-CLI (`IsAlphaCLI`), $\mathrm{L}$-$\alpha$-CLI (`IsLAlphaCLI`), proper $\alpha$-CLI
(`IsProperAlphaCLI`), and proper $\mathrm{L}$-$\alpha$-CLI (`IsProperLAlphaCLI`), together with
universe-polymorphic invariance under topological group isomorphisms and shared ordinal/tree-rank
comparison lemmas.

## Main declarations

- `Papers.arxiv_2605_24379.cliRank`, `Papers.arxiv_2605_24379.cliRank_eq_div_of_isDGNB`,
  `Papers.arxiv_2605_24379.omegaPart_dgnbRank_eq_omega_mul_cliRank`,
  `Papers.arxiv_2605_24379.cliRank_eq_iff`,
  `Papers.arxiv_2605_24379.cliRank_lt_omega_one`,
  `Papers.arxiv_2605_24379.lift_cliRank_eq_of_continuousMulEquiv`: the intrinsic CLI group rank
  $\mathrm{rank}(G) < \omega_1$ and its isomorphism invariance.
- `Papers.arxiv_2605_24379.IsAlphaCLI`, `Papers.arxiv_2605_24379.IsLAlphaCLI`,
  `Papers.arxiv_2605_24379.IsProperAlphaCLI`, `Papers.arxiv_2605_24379.IsProperLAlphaCLI`:
  the $\alpha$-CLI, $\mathrm{L}$-$\alpha$-CLI, proper $\alpha$-CLI, and proper
  $\mathrm{L}$-$\alpha$-CLI predicates, monotonicity, successor inclusion, and cross-universe
  isomorphism invariance (`isAlphaCLI_iff_of_lift_eq`, `isLAlphaCLI_iff_of_lift_eq`,
  `isProperAlphaCLI_iff_of_lift_eq`, `isProperLAlphaCLI_iff_of_lift_eq`).
- `Papers.arxiv_2605_24379.add_natCast_lt_add_natCast_iff`,
  `Papers.arxiv_2605_24379.add_natCast_le_add_natCast_iff`,
  `Papers.arxiv_2605_24379.add_natCast_lt_of_isSuccLimit`,
  `Papers.arxiv_2605_24379.treeNodeRank_add_treeLength_lt_treeRank`,
  `Papers.arxiv_2605_24379.natCast_le_treeNodeRank_of_chain`: ordinal and tree-rank helpers
  used across the hierarchy proofs.

## Source correspondence

- `manuV1.tex`, Section 2 (lines 387–402): definitions of
  $\mathrm{rank}(G)$, $\alpha$-CLI, $\mathrm{L}$-$\alpha$-CLI, proper $\alpha$-CLI, and proper
  $\mathrm{L}$-$\alpha$-CLI.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_24379

open Cardinal Filter Function Order Ordinal Set Topology

/-! ### 1. CLI Group Rank and the $\alpha$-CLI / $\mathrm{L}$-$\alpha$-CLI Predicates -/

section DefinitionsAndInvariance

universe u v

/-- The Ding–Wang ordinal rank $\mathrm{rank}(G)$ of a topological group $G$, defined as the unique
ordinal $\beta$ with $\omega(\rho(\mathcal{G})) = \omega \cdot \beta$ when $G$ admits a decreasing
open-subgroup basis $\mathcal{G} \in \mathrm{dgnb}(G)$, and $0$ otherwise. -/
noncomputable def cliRank (G : Type u) [Group G] [TopologicalSpace G] : Ordinal.{u} := by
  classical
  exact if h : ∃ G_seq : ℕ → OpenSubgroup G, IsDGNB G_seq then
    dgnbRank h.choose / Ordinal.omega0
  else 0

/-- Definitional unfolding of `cliRank`. -/
theorem cliRank_def (G : Type u) [Group G] [TopologicalSpace G] :
    cliRank G = by
      classical
      exact if h : ∃ G_seq : ℕ → OpenSubgroup G, IsDGNB G_seq then
        dgnbRank h.choose / Ordinal.omega0
      else 0 :=
  rfl

/-- For any `IsDGNB` sequence $G_{\mathrm{seq}}$ on a non-archimedean Polish group $G$,
$\mathrm{rank}(G) = \rho(\mathcal{G}) / \omega$. -/
theorem cliRank_eq_div_of_isDGNB {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G]
    [NonarchimedeanGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) :
    cliRank G = dgnbRank G_seq / Ordinal.omega0 := by
  classical
  rw [cliRank_def]
  split_ifs with hex
  · have hω := omegaPart_dgnbRank_eq hex.choose_spec hG
    rw [omegaPart_def, omegaPart_def] at hω
    exact (mul_right_injective₀ Ordinal.omega0_ne_zero) hω
  · exact (hex ⟨G_seq, hG⟩).elim

/-- For any `IsDGNB` sequence $G_{\mathrm{seq}}$ on a non-archimedean Polish group $G$,
$\omega(\rho(\mathcal{G})) = \omega \cdot \mathrm{rank}(G)$. -/
theorem omegaPart_dgnbRank_eq_omega_mul_cliRank {G : Type u} [Group G] [TopologicalSpace G]
    [PolishSpace G] [NonarchimedeanGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) :
    omegaPart (dgnbRank G_seq) = Ordinal.omega0 * cliRank G := by
  rw [cliRank_eq_div_of_isDGNB hG, ← omegaPart_def]

/-- Uniqueness characterization of `cliRank G`: $\mathrm{rank}(G) = \beta$ holds if and only if
$\omega(\rho(\mathcal{G})) = \omega \cdot \beta$ for every $\mathcal{G} \in \mathrm{dgnb}(G)$. -/
theorem cliRank_eq_iff {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G]
    [NonarchimedeanGroup G] {β : Ordinal.{u}} :
    cliRank G = β ↔
      ∀ G_seq : ℕ → OpenSubgroup G, IsDGNB G_seq →
        omegaPart (dgnbRank G_seq) = Ordinal.omega0 * β := by
  refine ⟨fun h G_seq hG ↦ h ▸ omegaPart_dgnbRank_eq_omega_mul_cliRank hG, fun hall ↦ ?_⟩
  obtain ⟨G_seq, hG⟩ := exists_isDGNB G
  have heq := (omegaPart_dgnbRank_eq_omega_mul_cliRank hG).symm.trans (hall G_seq hG)
  exact (mul_right_injective₀ Ordinal.omega0_ne_zero) heq

/-- Over any separable topological group $G$, $\mathrm{rank}(G) < \omega_1$. -/
theorem cliRank_lt_omega_one (G : Type u) [Group G] [TopologicalSpace G] [ContinuousMul G]
    [TopologicalSpace.SeparableSpace G] :
    cliRank G < Ordinal.omega 1 := by
  classical
  rw [cliRank_def]
  split_ifs with hex
  · have hle : dgnbRank hex.choose / Ordinal.omega0 ≤ dgnbRank hex.choose := by
      have h1ω : (1 : Ordinal.{u}) ≤ Ordinal.omega0 := by
        simpa only [Nat.cast_one] using (Ordinal.natCast_lt_omega0 1).le
      calc dgnbRank hex.choose / Ordinal.omega0
          = 1 * (dgnbRank hex.choose / Ordinal.omega0) := (one_mul _).symm
        _ ≤ Ordinal.omega0 * (dgnbRank hex.choose / Ordinal.omega0) :=
            mul_le_mul_left h1ω _
        _ ≤ dgnbRank hex.choose := Ordinal.mul_div_le _ _
    exact hle.trans_lt (dgnbRank_lt_omega_one hex.choose)
  · exact (Cardinal.isSuccLimit_omega 1).bot_lt

/-- Cross-universe invariance of `cliRank` under topological group isomorphisms between
non-archimedean Polish groups. -/
theorem lift_cliRank_eq_of_continuousMulEquiv {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [PolishSpace G] [NonarchimedeanGroup G]
    [Group H] [TopologicalSpace H] [PolishSpace H] [NonarchimedeanGroup H]
    (e : G ≃ₜ* H) :
    Ordinal.lift.{v} (cliRank G) = Ordinal.lift.{u} (cliRank H) := by
  obtain ⟨G_seq, hG⟩ := exists_isDGNB G
  have hH : IsDGNB (fun n ↦ (G_seq n).comap e.symm.toMonoidHom e.symm.continuous) :=
    hG.map_continuousMulEquiv e
  apply mul_right_injective₀ Ordinal.omega0_ne_zero
  calc Ordinal.omega0 * Ordinal.lift.{v} (cliRank G)
      = Ordinal.lift.{v} (Ordinal.omega0 * cliRank G) := by
          rw [Ordinal.lift_mul, Ordinal.lift_omega0]
    _ = Ordinal.lift.{v} (omegaPart (dgnbRank G_seq)) := by
          rw [omegaPart_dgnbRank_eq_omega_mul_cliRank hG]
    _ = omegaPart (Ordinal.lift.{v} (dgnbRank G_seq)) := lift_omegaPart.{u, v} (dgnbRank G_seq)
    _ = omegaPart (Ordinal.lift.{u}
          (dgnbRank (fun n ↦ (G_seq n).comap e.symm.toMonoidHom e.symm.continuous))) := by
          rw [lift_dgnbRank_eq_of_continuousMulEquiv e G_seq]
    _ = Ordinal.lift.{u} (omegaPart
          (dgnbRank (fun n ↦ (G_seq n).comap e.symm.toMonoidHom e.symm.continuous))) :=
          (lift_omegaPart.{v, u} _).symm
    _ = Ordinal.lift.{u} (Ordinal.omega0 * cliRank H) := by
          rw [omegaPart_dgnbRank_eq_omega_mul_cliRank hH]
    _ = Ordinal.omega0 * Ordinal.lift.{u} (cliRank H) := by
          rw [Ordinal.lift_mul, Ordinal.lift_omega0]

/-- Same-universe invariance of `cliRank` under topological group isomorphisms. -/
theorem cliRank_eq_of_continuousMulEquiv {G H : Type u}
    [Group G] [TopologicalSpace G] [PolishSpace G] [NonarchimedeanGroup G]
    [Group H] [TopologicalSpace H] [PolishSpace H] [NonarchimedeanGroup H]
    (e : G ≃ₜ* H) :
    cliRank G = cliRank H := by
  simpa only [Ordinal.lift_id] using lift_cliRank_eq_of_continuousMulEquiv e

/-- A topological group $G$ is **$\alpha$-CLI** (`IsAlphaCLI G α`) if $G$ is CLI and admits a
decreasing open-subgroup neighborhood basis $\mathcal{G} \in \mathrm{dgnb}(G)$ with
$\rho(\mathcal{G}) \le \omega \cdot \alpha$. -/
def IsAlphaCLI (G : Type u) [Group G] [TopologicalSpace G] (α : Ordinal.{u}) : Prop :=
  IsCLIGroup G ∧ ∃ G_seq : ℕ → OpenSubgroup G, IsDGNB G_seq ∧ dgnbRank G_seq ≤ Ordinal.omega0 * α

/-- Definitional unfolding of `IsAlphaCLI`. -/
theorem isAlphaCLI_def (G : Type u) [Group G] [TopologicalSpace G] (α : Ordinal.{u}) :
    IsAlphaCLI G α ↔
      IsCLIGroup G ∧
        ∃ G_seq : ℕ → OpenSubgroup G, IsDGNB G_seq ∧ dgnbRank G_seq ≤ Ordinal.omega0 * α :=
  Iff.rfl

/-- Characterization of `IsAlphaCLI` (`@[grind =]` without `@[simp]` to preserve `simpNF`). -/
@[grind =]
theorem isAlphaCLI_iff {G : Type u} [Group G] [TopologicalSpace G] {α : Ordinal.{u}} :
    IsAlphaCLI G α ↔
      IsCLIGroup G ∧
        ∃ G_seq : ℕ → OpenSubgroup G, IsDGNB G_seq ∧ dgnbRank G_seq ≤ Ordinal.omega0 * α :=
  Iff.rfl

/-- Every $\alpha$-CLI group is a CLI group. -/
theorem IsAlphaCLI.isCLIGroup {G : Type u} [Group G] [TopologicalSpace G] {α : Ordinal.{u}}
    (h : IsAlphaCLI G α) : IsCLIGroup G :=
  h.1

/-- Monotonicity of `IsAlphaCLI G α` in the ordinal $\alpha$. -/
theorem IsAlphaCLI.mono {G : Type u} [Group G] [TopologicalSpace G] {α β : Ordinal.{u}}
    (hαβ : α ≤ β) (h : IsAlphaCLI G α) : IsAlphaCLI G β := by
  obtain ⟨hCLI, G_seq, hG, hrank⟩ := h
  exact ⟨hCLI, G_seq, hG, hrank.trans (mul_le_mul_right hαβ Ordinal.omega0)⟩

/-- On a non-archimedean Polish group $G$ with any fixed `IsDGNB G_seq`, `IsAlphaCLI G α` holds if
and only if $G$ is CLI and $\rho(\mathcal{G}) \le \omega \cdot \alpha$. -/
theorem isAlphaCLI_iff_of_isDGNB {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G]
    [NonarchimedeanGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq)
    (α : Ordinal.{u}) :
    IsAlphaCLI G α ↔ IsCLIGroup G ∧ dgnbRank G_seq ≤ Ordinal.omega0 * α := by
  rw [isAlphaCLI_def]
  exact ⟨fun ⟨hCLI, S, hS, hr⟩ ↦ ⟨hCLI, (dgnbRank_le_omega_mul_iff hS hG α).mp hr⟩,
    fun ⟨hCLI, hr⟩ ↦ ⟨hCLI, G_seq, hG, hr⟩⟩

/-- On a non-archimedean Polish group $G$, `IsAlphaCLI G α` holds if and only if $G$ is CLI and
every $\mathcal{G} \in \mathrm{dgnb}(G)$ satisfies $\rho(\mathcal{G}) \le \omega \cdot \alpha$. -/
theorem isAlphaCLI_iff_forall_isDGNB {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G]
    [NonarchimedeanGroup G] (α : Ordinal.{u}) :
    IsAlphaCLI G α ↔
      IsCLIGroup G ∧
        ∀ G_seq : ℕ → OpenSubgroup G, IsDGNB G_seq → dgnbRank G_seq ≤ Ordinal.omega0 * α := by
  obtain ⟨G₀, hG₀⟩ := exists_isDGNB G
  rw [isAlphaCLI_iff_of_isDGNB hG₀ α]
  exact ⟨fun ⟨hCLI, hr⟩ ↦ ⟨hCLI, fun S hS ↦ (dgnbRank_le_omega_mul_iff hG₀ hS α).mp hr⟩,
    fun ⟨hCLI, hall⟩ ↦ ⟨hCLI, hall G₀ hG₀⟩⟩

/-- A topological group $G$ is **$\mathrm{L}$-$\alpha$-CLI** (`IsLAlphaCLI G α`) if $G$ is CLI and
admits a decreasing open-subgroup neighborhood basis $\mathcal{G} \in \mathrm{dgnb}(G)$ with
$\omega(\rho(\mathcal{G})) \le \omega \cdot \alpha$. -/
def IsLAlphaCLI (G : Type u) [Group G] [TopologicalSpace G] (α : Ordinal.{u}) : Prop :=
  IsCLIGroup G ∧
    ∃ G_seq : ℕ → OpenSubgroup G, IsDGNB G_seq ∧ omegaPart (dgnbRank G_seq) ≤ Ordinal.omega0 * α

/-- Definitional unfolding of `IsLAlphaCLI`. -/
theorem isLAlphaCLI_def (G : Type u) [Group G] [TopologicalSpace G] (α : Ordinal.{u}) :
    IsLAlphaCLI G α ↔
      IsCLIGroup G ∧
        ∃ G_seq : ℕ → OpenSubgroup G,
          IsDGNB G_seq ∧ omegaPart (dgnbRank G_seq) ≤ Ordinal.omega0 * α :=
  Iff.rfl

/-- Characterization of `IsLAlphaCLI` (`@[grind =]` without `@[simp]` to preserve `simpNF`). -/
@[grind =]
theorem isLAlphaCLI_iff {G : Type u} [Group G] [TopologicalSpace G] {α : Ordinal.{u}} :
    IsLAlphaCLI G α ↔
      IsCLIGroup G ∧
        ∃ G_seq : ℕ → OpenSubgroup G,
          IsDGNB G_seq ∧ omegaPart (dgnbRank G_seq) ≤ Ordinal.omega0 * α :=
  Iff.rfl

/-- Every $\mathrm{L}$-$\alpha$-CLI group is a CLI group. -/
theorem IsLAlphaCLI.isCLIGroup {G : Type u} [Group G] [TopologicalSpace G] {α : Ordinal.{u}}
    (h : IsLAlphaCLI G α) : IsCLIGroup G :=
  h.1

/-- Monotonicity of `IsLAlphaCLI G α` in the ordinal $\alpha$. -/
theorem IsLAlphaCLI.mono {G : Type u} [Group G] [TopologicalSpace G] {α β : Ordinal.{u}}
    (hαβ : α ≤ β) (h : IsLAlphaCLI G α) : IsLAlphaCLI G β := by
  obtain ⟨hCLI, G_seq, hG, hrank⟩ := h
  exact ⟨hCLI, G_seq, hG, hrank.trans (mul_le_mul_right hαβ Ordinal.omega0)⟩

/-- On a non-archimedean Polish group $G$ with any fixed `IsDGNB G_seq`, `IsLAlphaCLI G α` holds if
and only if $G$ is CLI and $\omega(\rho(\mathcal{G})) \le \omega \cdot \alpha$. -/
theorem isLAlphaCLI_iff_of_isDGNB {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G]
    [NonarchimedeanGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq)
    (α : Ordinal.{u}) :
    IsLAlphaCLI G α ↔ IsCLIGroup G ∧ omegaPart (dgnbRank G_seq) ≤ Ordinal.omega0 * α := by
  rw [isLAlphaCLI_def]
  exact ⟨fun ⟨hCLI, S, hS, hr⟩ ↦ ⟨hCLI, omegaPart_dgnbRank_eq hS hG ▸ hr⟩,
    fun ⟨hCLI, hr⟩ ↦ ⟨hCLI, G_seq, hG, hr⟩⟩

/-- On a non-archimedean Polish group $G$, `IsLAlphaCLI G α` holds if and only if $G$ is CLI and
$\mathrm{rank}(G) \le \alpha$. -/
theorem isLAlphaCLI_iff_cliRank_le {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G]
    [NonarchimedeanGroup G] (α : Ordinal.{u}) :
    IsLAlphaCLI G α ↔ IsCLIGroup G ∧ cliRank G ≤ α := by
  obtain ⟨G_seq, hG⟩ := exists_isDGNB G
  rw [isLAlphaCLI_iff_of_isDGNB hG α, omegaPart_dgnbRank_eq_omega_mul_cliRank hG,
    mul_le_mul_iff_right₀ Ordinal.omega0_pos]

/-- Every $\alpha$-CLI group is $\mathrm{L}$-$\alpha$-CLI. -/
theorem IsAlphaCLI.isLAlphaCLI {G : Type u} [Group G] [TopologicalSpace G] {α : Ordinal.{u}}
    (h : IsAlphaCLI G α) : IsLAlphaCLI G α := by
  obtain ⟨hCLI, G_seq, hG, hrank⟩ := h
  exact ⟨hCLI, G_seq, hG, (omegaPart_le _).trans hrank⟩

/-- Every $\mathrm{L}$-$\alpha$-CLI group is $(\alpha + 1)$-CLI. -/
theorem IsLAlphaCLI.isAlphaCLI_succ {G : Type u} [Group G] [TopologicalSpace G] {α : Ordinal.{u}}
    (h : IsLAlphaCLI G α) : IsAlphaCLI G (α + 1) := by
  obtain ⟨hCLI, G_seq, hG, hω⟩ := h
  have hlt : dgnbRank G_seq < Ordinal.omega0 * Order.succ α :=
    omegaPart_le_omega_mul_iff.mp hω
  rw [Order.succ_eq_add_one] at hlt
  exact ⟨hCLI, G_seq, hG, hlt.le⟩

/-- A topological group $G$ is **proper $\alpha$-CLI** (`IsProperAlphaCLI G α`) if $G$ is
$\alpha$-CLI and is not $\mathrm{L}$-$\beta$-CLI for any $\beta < \alpha$. -/
def IsProperAlphaCLI (G : Type u) [Group G] [TopologicalSpace G] (α : Ordinal.{u}) : Prop :=
  IsAlphaCLI G α ∧ ∀ β < α, ¬ IsLAlphaCLI G β

/-- Definitional unfolding of `IsProperAlphaCLI`. -/
theorem isProperAlphaCLI_def (G : Type u) [Group G] [TopologicalSpace G] (α : Ordinal.{u}) :
    IsProperAlphaCLI G α ↔ IsAlphaCLI G α ∧ ∀ β < α, ¬ IsLAlphaCLI G β :=
  Iff.rfl

/-- Characterization of `IsProperAlphaCLI` (`@[grind =]`). -/
@[grind =]
theorem isProperAlphaCLI_iff {G : Type u} [Group G] [TopologicalSpace G] {α : Ordinal.{u}} :
    IsProperAlphaCLI G α ↔ IsAlphaCLI G α ∧ ∀ β < α, ¬ IsLAlphaCLI G β :=
  Iff.rfl

/-- A topological group $G$ is **proper $\mathrm{L}$-$\alpha$-CLI** (`IsProperLAlphaCLI G α`) if $G$
is $\mathrm{L}$-$\alpha$-CLI and is not $\alpha$-CLI. -/
def IsProperLAlphaCLI (G : Type u) [Group G] [TopologicalSpace G] (α : Ordinal.{u}) : Prop :=
  IsLAlphaCLI G α ∧ ¬ IsAlphaCLI G α

/-- Definitional unfolding of `IsProperLAlphaCLI`. -/
theorem isProperLAlphaCLI_def (G : Type u) [Group G] [TopologicalSpace G] (α : Ordinal.{u}) :
    IsProperLAlphaCLI G α ↔ IsLAlphaCLI G α ∧ ¬ IsAlphaCLI G α :=
  Iff.rfl

/-- Characterization of `IsProperLAlphaCLI` (`@[grind =]`). -/
@[grind =]
theorem isProperLAlphaCLI_iff {G : Type u} [Group G] [TopologicalSpace G] {α : Ordinal.{u}} :
    IsProperLAlphaCLI G α ↔ IsLAlphaCLI G α ∧ ¬ IsAlphaCLI G α :=
  Iff.rfl

/-- Universe-polymorphic invariance of `IsAlphaCLI` across `e : G ≃ₜ* H` whenever
`Ordinal.lift.{v} αG = Ordinal.lift.{u} αH`. -/
theorem isAlphaCLI_iff_of_lift_eq {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (e : G ≃ₜ* H) {αG : Ordinal.{u}} {αH : Ordinal.{v}}
    (hα : Ordinal.lift.{v} αG = Ordinal.lift.{u} αH) :
    IsAlphaCLI G αG ↔ IsAlphaCLI H αH := by
  constructor
  · rintro ⟨hCLI, G_seq, hG, hrank⟩
    refine ⟨(isCLIGroup_iff_of_continuousMulEquiv e).mp hCLI,
      fun n ↦ (G_seq n).comap e.symm.toMonoidHom e.symm.continuous,
      hG.map_continuousMulEquiv e, ?_⟩
    rw [← Ordinal.lift_le.{u}]
    calc Ordinal.lift.{u}
          (dgnbRank (fun n ↦ (G_seq n).comap e.symm.toMonoidHom e.symm.continuous))
        = Ordinal.lift.{v} (dgnbRank G_seq) :=
          (lift_dgnbRank_eq_of_continuousMulEquiv e G_seq).symm
      _ ≤ Ordinal.lift.{v} (Ordinal.omega0 * αG) := Ordinal.lift_le.mpr hrank
      _ = Ordinal.lift.{u} (Ordinal.omega0 * αH) := by
          rw [Ordinal.lift_mul, Ordinal.lift_mul, Ordinal.lift_omega0, Ordinal.lift_omega0, hα]
  · rintro ⟨hCLI, H_seq, hH, hrank⟩
    refine ⟨(isCLIGroup_iff_of_continuousMulEquiv e).mpr hCLI,
      fun n ↦ (H_seq n).comap e.toMonoidHom e.continuous,
      hH.comap_continuousMulEquiv e, ?_⟩
    rw [← Ordinal.lift_le.{v}]
    calc Ordinal.lift.{v} (dgnbRank (fun n ↦ (H_seq n).comap e.toMonoidHom e.continuous))
        = Ordinal.lift.{u} (dgnbRank H_seq) :=
          (lift_dgnbRank_eq_of_continuousMulEquiv e.symm H_seq).symm
      _ ≤ Ordinal.lift.{u} (Ordinal.omega0 * αH) := Ordinal.lift_le.mpr hrank
      _ = Ordinal.lift.{v} (Ordinal.omega0 * αG) := by
          rw [Ordinal.lift_mul, Ordinal.lift_mul, Ordinal.lift_omega0, Ordinal.lift_omega0, hα]

/-- Universe-polymorphic invariance of `IsAlphaCLI` for ordinals lifted from `Ordinal.{0}`. -/
theorem isAlphaCLI_lift_iff {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (e : G ≃ₜ* H) (α : Ordinal.{0}) :
    IsAlphaCLI G (Ordinal.lift.{u} α) ↔ IsAlphaCLI H (Ordinal.lift.{v} α) :=
  isAlphaCLI_iff_of_lift_eq e (by simp)

/-- Same-universe invariance of `IsAlphaCLI` across `e : G ≃ₜ* G'`. -/
theorem isAlphaCLI_iff_of_continuousMulEquiv {G G' : Type u}
    [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    (e : G ≃ₜ* G') (α : Ordinal.{u}) :
    IsAlphaCLI G α ↔ IsAlphaCLI G' α :=
  isAlphaCLI_iff_of_lift_eq e rfl

/-- Universe-polymorphic invariance of `IsLAlphaCLI` across `e : G ≃ₜ* H` whenever
`Ordinal.lift.{v} αG = Ordinal.lift.{u} αH`. -/
theorem isLAlphaCLI_iff_of_lift_eq {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (e : G ≃ₜ* H) {αG : Ordinal.{u}} {αH : Ordinal.{v}}
    (hα : Ordinal.lift.{v} αG = Ordinal.lift.{u} αH) :
    IsLAlphaCLI G αG ↔ IsLAlphaCLI H αH := by
  constructor
  · rintro ⟨hCLI, G_seq, hG, hω⟩
    refine ⟨(isCLIGroup_iff_of_continuousMulEquiv e).mp hCLI,
      fun n ↦ (G_seq n).comap e.symm.toMonoidHom e.symm.continuous,
      hG.map_continuousMulEquiv e, ?_⟩
    rw [← Ordinal.lift_le.{u}]
    calc Ordinal.lift.{u}
          (omegaPart (dgnbRank (fun n ↦ (G_seq n).comap e.symm.toMonoidHom e.symm.continuous)))
        = omegaPart (Ordinal.lift.{u}
            (dgnbRank (fun n ↦ (G_seq n).comap e.symm.toMonoidHom e.symm.continuous))) :=
          lift_omegaPart.{v, u} _
      _ = omegaPart (Ordinal.lift.{v} (dgnbRank G_seq)) := by
          rw [lift_dgnbRank_eq_of_continuousMulEquiv e G_seq]
      _ = Ordinal.lift.{v} (omegaPart (dgnbRank G_seq)) := (lift_omegaPart.{u, v} _).symm
      _ ≤ Ordinal.lift.{v} (Ordinal.omega0 * αG) := Ordinal.lift_le.mpr hω
      _ = Ordinal.lift.{u} (Ordinal.omega0 * αH) := by
          rw [Ordinal.lift_mul, Ordinal.lift_mul, Ordinal.lift_omega0, Ordinal.lift_omega0, hα]
  · rintro ⟨hCLI, H_seq, hH, hω⟩
    refine ⟨(isCLIGroup_iff_of_continuousMulEquiv e).mpr hCLI,
      fun n ↦ (H_seq n).comap e.toMonoidHom e.continuous,
      hH.comap_continuousMulEquiv e, ?_⟩
    rw [← Ordinal.lift_le.{v}]
    calc Ordinal.lift.{v}
          (omegaPart (dgnbRank (fun n ↦ (H_seq n).comap e.toMonoidHom e.continuous)))
        = omegaPart (Ordinal.lift.{v}
            (dgnbRank (fun n ↦ (H_seq n).comap e.toMonoidHom e.continuous))) :=
          lift_omegaPart.{u, v} _
      _ = omegaPart (Ordinal.lift.{u} (dgnbRank H_seq)) := by
          have h_eq : (fun n ↦ (H_seq n).comap e.symm.symm.toMonoidHom e.symm.symm.continuous) =
              fun n ↦ (H_seq n).comap e.toMonoidHom e.continuous :=
            funext fun _ ↦ OpenSubgroup.ext fun _ ↦ Iff.rfl
          rw [lift_dgnbRank_eq_of_continuousMulEquiv e.symm H_seq, h_eq]
      _ = Ordinal.lift.{u} (omegaPart (dgnbRank H_seq)) := (lift_omegaPart.{v, u} _).symm
      _ ≤ Ordinal.lift.{u} (Ordinal.omega0 * αH) := Ordinal.lift_le.mpr hω
      _ = Ordinal.lift.{v} (Ordinal.omega0 * αG) := by
          rw [Ordinal.lift_mul, Ordinal.lift_mul, Ordinal.lift_omega0, Ordinal.lift_omega0, hα]

/-- Universe-polymorphic invariance of `IsLAlphaCLI` for ordinals lifted from `Ordinal.{0}`. -/
theorem isLAlphaCLI_lift_iff {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (e : G ≃ₜ* H) (α : Ordinal.{0}) :
    IsLAlphaCLI G (Ordinal.lift.{u} α) ↔ IsLAlphaCLI H (Ordinal.lift.{v} α) :=
  isLAlphaCLI_iff_of_lift_eq e (by simp)

/-- Same-universe invariance of `IsLAlphaCLI` across `e : G ≃ₜ* G'`. -/
theorem isLAlphaCLI_iff_of_continuousMulEquiv {G G' : Type u}
    [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    (e : G ≃ₜ* G') (α : Ordinal.{u}) :
    IsLAlphaCLI G α ↔ IsLAlphaCLI G' α :=
  isLAlphaCLI_iff_of_lift_eq e rfl

/-- Universe-polymorphic invariance of `IsProperAlphaCLI` across `e : G ≃ₜ* H` whenever
`Ordinal.lift.{v} αG = Ordinal.lift.{u} αH`. -/
theorem isProperAlphaCLI_iff_of_lift_eq {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (e : G ≃ₜ* H) {αG : Ordinal.{u}} {αH : Ordinal.{v}}
    (hα : Ordinal.lift.{v} αG = Ordinal.lift.{u} αH) :
    IsProperAlphaCLI G αG ↔ IsProperAlphaCLI H αH := by
  rw [isProperAlphaCLI_def, isProperAlphaCLI_def, isAlphaCLI_iff_of_lift_eq e hα]
  refine and_congr_right fun _ ↦ ⟨fun hnot βH hβH hL ↦ ?_, fun hnot βG hβG hL ↦ ?_⟩
  · obtain ⟨βG, hβG, hβeq⟩ := Ordinal.lt_lift_iff.mp (hα.symm ▸ Ordinal.lift_lt.mpr hβH)
    exact hnot βG hβG ((isLAlphaCLI_iff_of_lift_eq e hβeq).mpr hL)
  · obtain ⟨βH, hβH, hβeq⟩ := Ordinal.lt_lift_iff.mp (hα ▸ Ordinal.lift_lt.mpr hβG)
    exact hnot βH hβH ((isLAlphaCLI_iff_of_lift_eq e hβeq.symm).mp hL)

/-- Same-universe invariance of `IsProperAlphaCLI` across `e : G ≃ₜ* G'`. -/
theorem isProperAlphaCLI_iff_of_continuousMulEquiv {G G' : Type u}
    [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    (e : G ≃ₜ* G') (α : Ordinal.{u}) :
    IsProperAlphaCLI G α ↔ IsProperAlphaCLI G' α :=
  isProperAlphaCLI_iff_of_lift_eq e rfl

/-- Universe-polymorphic invariance of `IsProperLAlphaCLI` across `e : G ≃ₜ* H` whenever
`Ordinal.lift.{v} αG = Ordinal.lift.{u} αH`. -/
theorem isProperLAlphaCLI_iff_of_lift_eq {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (e : G ≃ₜ* H) {αG : Ordinal.{u}} {αH : Ordinal.{v}}
    (hα : Ordinal.lift.{v} αG = Ordinal.lift.{u} αH) :
    IsProperLAlphaCLI G αG ↔ IsProperLAlphaCLI H αH := by
  rw [isProperLAlphaCLI_def, isProperLAlphaCLI_def, isLAlphaCLI_iff_of_lift_eq e hα,
    isAlphaCLI_iff_of_lift_eq e hα]

/-- Same-universe invariance of `IsProperLAlphaCLI` across `e : G ≃ₜ* G'`. -/
theorem isProperLAlphaCLI_iff_of_continuousMulEquiv {G G' : Type u}
    [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    (e : G ≃ₜ* G') (α : Ordinal.{u}) :
    IsProperLAlphaCLI G α ↔ IsProperLAlphaCLI G' α :=
  isProperLAlphaCLI_iff_of_lift_eq e rfl

end DefinitionsAndInvariance

/-! ### 2. Shared Ordinal and Tree-Rank Helpers -/

section Helpers

universe u

/-- Strict right-cancellation for adding a finite ordinal `(n : Ordinal.{u})`. -/
theorem add_natCast_lt_add_natCast_iff {x y : Ordinal.{u}} (n : ℕ) :
    x + (n : Ordinal.{u}) < y + (n : Ordinal.{u}) ↔ x < y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← add_assoc, ← Order.succ_eq_add_one,
      ← Order.succ_eq_add_one, Order.succ_lt_succ_iff, ih]

/-- Non-strict right-cancellation for adding a finite ordinal `(n : Ordinal.{u})`. -/
theorem add_natCast_le_add_natCast_iff {x y : Ordinal.{u}} (n : ℕ) :
    x + (n : Ordinal.{u}) ≤ y + (n : Ordinal.{u}) ↔ x ≤ y := by
  rw [← not_lt, add_natCast_lt_add_natCast_iff, not_lt]

/-- Adding any finite ordinal to an ordinal strictly below a limit ordinal stays below it. -/
theorem add_natCast_lt_of_isSuccLimit {x l : Ordinal.{u}} (hl : Order.IsSuccLimit l)
    (hx : x < l) (n : ℕ) :
    x + (n : Ordinal.{u}) < l := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← Order.succ_eq_add_one]
    exact hl.succ_lt ih

/-- Sum of node rank and tree length at any node of a well-founded tree is strictly less than
the tree rank. -/
theorem treeNodeRank_add_treeLength_lt_treeRank {T : Type u} {r : T → T → Prop}
    (hr : IsTree r) (hwf : IsWellFoundedTree r) (b : T) :
    treeNodeRank r b + (treeLength r b : Ordinal.{u}) < treeRank r := by
  suffices ∀ (j : ℕ) (x : T), treeLength r x = j →
      treeNodeRank r x + (j : Ordinal.{u}) < treeRank r from this (treeLength r b) b rfl
  intro j
  induction j with
  | zero => intro x _; simpa using treeNodeRank_lt_treeRank hwf x
  | succ d ih =>
    intro x hx
    obtain ⟨p, ⟨hpx, hp_len⟩, -⟩ :=
      hr.existsUnique_rel_of_lt_treeLength x (k := d) (by omega)
    have hle_p : treeNodeRank r x + 1 ≤ treeNodeRank r p :=
      Order.add_one_le_of_lt (treeNodeRank_lt_of_rel hwf hpx)
    have hcast : ((d + 1 : ℕ) : Ordinal.{u}) = 1 + (d : Ordinal.{u}) := by
      rw [Nat.add_comm d 1, Nat.cast_add, Nat.cast_one]
    rw [hcast, ← add_assoc]
    exact ((add_natCast_le_add_natCast_iff d).mpr hle_p).trans_lt (ih p hp_len)

/-- Lower bound on node rank at the start of a finite increasing chain of length `m` in a
well-founded tree. -/
theorem natCast_le_treeNodeRank_of_chain {T : Type u} {r : T → T → Prop}
    (hwf : IsWellFoundedTree r) {m : ℕ} (a : ℕ → T) (hchain : ∀ i < m, r (a i) (a (i + 1))) :
    (m : Ordinal.{u}) ≤ treeNodeRank r (a 0) := by
  suffices ∀ j ≤ m, (j : Ordinal.{u}) ≤ treeNodeRank r (a (m - j)) by
    simpa using this m le_rfl
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hj_lt : m - (j + 1) < m := by omega
    have hstep : m - (j + 1) + 1 = m - j := by omega
    have hrel : r (a (m - (j + 1))) (a (m - j)) := hstep ▸ hchain (m - (j + 1)) hj_lt
    have hlt := (ih (by omega)).trans_lt (treeNodeRank_lt_of_rel hwf hrel)
    rw [Nat.cast_add, Nat.cast_one, ← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt hlt

end Helpers

end Papers.arxiv_2605_24379
