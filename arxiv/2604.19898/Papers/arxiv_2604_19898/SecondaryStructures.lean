module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Pedon, "Analytical properties of
   $q$-metallic numbers", arXiv:2604.19898 (v2), https://arxiv.org/abs/2604.19898. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.Motzkin
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# RNA Secondary Structures and Peakless Motzkin Paths

Formalizes Waterman's graph-theoretic model of RNA secondary structures on `{0, ..., l - 1}`
(including rank-`n` secondary structures), the equivalence of strict `h`-bond noncrossing with
non-strict all-edge noncrossing, the explicit step-by-step bijection with peakless Motzkin paths,
and the concrete size-`10` secondary structure and peakless Motzkin path diagrams from Section 1
of `arXiv:2604.19898v2`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_19898.IsPBond`, `Papers.arxiv_2604_19898.IsHBondOfRank`,
  `Papers.arxiv_2604_19898.IsHBond`, `Papers.arxiv_2604_19898.IsRNASecondaryStructureOfRank`,
  `Papers.arxiv_2604_19898.IsRNASecondaryStructure`,
  `Papers.arxiv_2604_19898.RNASecondaryStructure`: Waterman's RNA secondary structures and
  rank-`n` refinements on `SimpleGraph (Fin l)`.
* `Papers.arxiv_2604_19898.noncrossing_isHBond_iff_nonStrict_adj`,
  `Papers.arxiv_2604_19898.isRNASecondaryStructure_iff_nonStrict_adj`,
  `Papers.arxiv_2604_19898.not_strict_adj_noncrossing_of_exists_isHBond`,
  `Papers.arxiv_2604_19898.IsRNASecondaryStructureOfRank.antitone`: equivalence of strict
  `h`-bond noncrossing with non-strict all-edge noncrossing, refutation of strict all-edge
  noncrossing whenever an `h`-bond exists, and antitonicity in the rank `n ≥ 1`.
* `Papers.arxiv_2604_19898.IsPeaklessPath`, `Papers.arxiv_2604_19898.PeaklessMotzkinPath`,
  `Papers.arxiv_2604_19898.IsMatchedPair`,
  `Papers.arxiv_2604_19898.rnaToPeaklessMotzkinEquiv`,
  `Papers.arxiv_2604_19898.fig1SecondaryStructure`,
  `Papers.arxiv_2604_19898.rnaToPeaklessMotzkinEquiv_fig1_steps`,
  `Papers.arxiv_2604_19898.rnaToPeaklessMotzkinEquiv_fig1_heights`: peakless Motzkin paths,
  matched up/down step pairs, explicit bijection with RNA secondary structures, and verification
  of the concrete size-`10` diagram.

## Source correspondence

* `q-metallic_AX_2026-09-24.tex` (`arXiv:2604.19898v2`):
  - Waterman's definition (L301–310) & Remark 1.1 (L344–347): `IsPBond`, `IsHBondOfRank`,
    `IsHBond`, `IsRNASecondaryStructureOfRank`, `IsRNASecondaryStructure`,
    `RNASecondaryStructure`, `IsRNASecondaryStructureOfRank.antitone`,
    `setOf_isRNASecondaryStructureOfRank_subset`, `setOf_isRNASecondaryStructureOfRank_one`.
  - `\label{fig-ss}` (L313–317) & `\label{fig-Motzkin}` (L319–342): `IsPeaklessPath`,
    `PeaklessMotzkinPath`, `rnaToPeaklessMotzkinEquiv`,
    `rnaToPeaklessMotzkinEquiv_step_eq_up_iff`, `rnaToPeaklessMotzkinEquiv_step_eq_down_iff`,
    `rnaToPeaklessMotzkinEquiv_step_eq_level_iff`, `fig1SecondaryStructure`,
    `rnaToPeaklessMotzkinEquiv_fig1_steps`, `rnaToPeaklessMotzkinEquiv_fig1_heights`.

## Formalization notes

* Condition (iii) of Waterman's definition (L305) states strict inequalities `a < d < b` for "two
  edges `{a, b}` and `{c, d}` with `a < c < b`", explaining "this means that h-bonds do not
  cross". Applied literally to `p`-bonds `{c, d} = {b - 1, b}`, strict `d < b` refutes every
  graph containing an `h`-bond (`not_strict_adj_noncrossing_of_exists_isHBond`,
  `not_strict_adj_noncrossing_fig1SecondaryStructure`); restricting strict `a < d < b` to
  `h`-bonds is equivalent to `a ≤ d ≤ b` on all edges (`noncrossing_isHBond_iff_nonStrict_adj`).
-/

public section

namespace Papers.arxiv_2604_19898

open Finset

private theorem abs_sub_eq_one_iff_nat (x y : ℕ) :
    |(x : ℤ) - (y : ℤ)| = 1 ↔ x + 1 = y ∨ y + 1 = x := by
  rcases le_total (x : ℤ) (y : ℤ) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]; omega
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; omega

private theorem lt_abs_sub_iff_nat (n x y : ℕ) :
    (n : ℤ) < |(x : ℤ) - (y : ℤ)| ↔ x + n + 1 ≤ y ∨ y + n + 1 ≤ x := by
  rcases le_total (x : ℤ) (y : ℤ) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]; omega
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; omega

/-! ### Waterman's RNA secondary structures -/

/-- Two nucleotide positions `a, b : Fin l` form a phosphate backbone bond (`p`-bond) when they
are consecutive along `{0, ..., l - 1}`, i.e. `|(a : ℤ) - (b : ℤ)| = 1`. -/
def IsPBond {l : ℕ} (a b : Fin l) : Prop :=
  |(a.1 : ℤ) - (b.1 : ℤ)| = 1

@[simp, grind =]
theorem isPBond_iff {l : ℕ} (a b : Fin l) :
    IsPBond a b ↔ |(a.1 : ℤ) - (b.1 : ℤ)| = 1 := by
  rfl

/-- Decidability of `IsPBond`. -/
scoped instance instDecidableIsPBond {l : ℕ} (a b : Fin l) : Decidable (IsPBond a b) :=
  decidable_of_iff (|(a.1 : ℤ) - (b.1 : ℤ)| = 1) (isPBond_iff a b).symm

/-- Symmetry of `IsPBond`. -/
theorem IsPBond.symm {l : ℕ} {a b : Fin l} (h : IsPBond a b) : IsPBond b a := by
  rw [isPBond_iff] at h ⊢; rwa [abs_sub_comm]

/-- Distinctness of endpoints of a `p`-bond. -/
theorem IsPBond.ne {l : ℕ} {a b : Fin l} (h : IsPBond a b) : a ≠ b := by
  rintro rfl; simp [isPBond_iff] at h

/-- An edge `{a, b}` of `G : SimpleGraph (Fin l)` is a hydrogen bond (`h`-bond) of rank `n` when
`G.Adj a b` and the endpoint distance strictly exceeds `n`. -/
def IsHBondOfRank (n : ℕ) {l : ℕ} (G : SimpleGraph (Fin l)) (a b : Fin l) : Prop :=
  G.Adj a b ∧ (n : ℤ) < |(a.1 : ℤ) - (b.1 : ℤ)|

@[simp, grind =]
theorem isHBondOfRank_iff (n : ℕ) {l : ℕ} (G : SimpleGraph (Fin l)) (a b : Fin l) :
    IsHBondOfRank n G a b ↔ G.Adj a b ∧ (n : ℤ) < |(a.1 : ℤ) - (b.1 : ℤ)| := by
  rfl

/-- Decidability of `IsHBondOfRank` when `G.Adj a b` is decidable. -/
scoped instance instDecidableIsHBondOfRank (n : ℕ) {l : ℕ} (G : SimpleGraph (Fin l))
    (a b : Fin l) [Decidable (G.Adj a b)] : Decidable (IsHBondOfRank n G a b) :=
  decidable_of_iff _ (isHBondOfRank_iff n G a b).symm

/-- Symmetry of `IsHBondOfRank`. -/
theorem IsHBondOfRank.symm {n l : ℕ} {G : SimpleGraph (Fin l)} {a b : Fin l}
    (h : IsHBondOfRank n G a b) : IsHBondOfRank n G b a := by
  rw [isHBondOfRank_iff] at h ⊢
  exact ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2⟩

/-- An edge `{a, b}` of `G : SimpleGraph (Fin l)` is a hydrogen bond (`h`-bond) when `G.Adj a b`
and `|(a : ℤ) - (b : ℤ)| ≥ 2` (i.e. rank `1`). -/
def IsHBond {l : ℕ} (G : SimpleGraph (Fin l)) (a b : Fin l) : Prop :=
  IsHBondOfRank 1 G a b

@[simp, grind =]
theorem isHBond_iff {l : ℕ} (G : SimpleGraph (Fin l)) (a b : Fin l) :
    IsHBond G a b ↔ G.Adj a b ∧ (1 : ℤ) < |(a.1 : ℤ) - (b.1 : ℤ)| := by
  rfl

/-- Characterization of `IsHBond` via `2 ≤ |(a : ℤ) - (b : ℤ)|`. -/
theorem isHBond_iff_two_le {l : ℕ} (G : SimpleGraph (Fin l)) (a b : Fin l) :
    IsHBond G a b ↔ G.Adj a b ∧ 2 ≤ |(a.1 : ℤ) - (b.1 : ℤ)| := by
  rw [isHBond_iff]; exact and_congr_right fun _ ↦ by omega

/-- Decidability of `IsHBond` when `G.Adj a b` is decidable. -/
scoped instance instDecidableIsHBond {l : ℕ} (G : SimpleGraph (Fin l)) (a b : Fin l)
    [Decidable (G.Adj a b)] : Decidable (IsHBond G a b) :=
  decidable_of_iff _ (isHBond_iff G a b).symm

/-- Symmetry of `IsHBond`. -/
theorem IsHBond.symm {l : ℕ} {G : SimpleGraph (Fin l)} {a b : Fin l} (h : IsHBond G a b) :
    IsHBond G b a := by
  rw [isHBond_iff] at h ⊢
  exact ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2⟩

/-- A simple graph `G` on `Fin l` is an RNA secondary structure of rank `n` if:
(i) every backbone `p`-bond is an edge of `G`;
(ii) every non-`p`-bond edge of `G` has endpoint distance `> n`, and each vertex is incident to
at most one `h`-bond of rank `n`;
(iii) `h`-bonds of rank `n` do not cross (`a < c < b` implies `a < d < b`). -/
def IsRNASecondaryStructureOfRank (n : ℕ) {l : ℕ} (G : SimpleGraph (Fin l)) : Prop :=
  (∀ a b : Fin l, IsPBond a b → G.Adj a b) ∧
    (∀ a b : Fin l, G.Adj a b → IsPBond a b ∨ (n : ℤ) < |(a.1 : ℤ) - (b.1 : ℤ)|) ∧
    (∀ a b₁ b₂ : Fin l, IsHBondOfRank n G a b₁ → IsHBondOfRank n G a b₂ → b₁ = b₂) ∧
    (∀ a b c d : Fin l,
      IsHBondOfRank n G a b → IsHBondOfRank n G c d → a < c → c < b → a < d ∧ d < b)

/-- Explicit conjunction expansion of `IsRNASecondaryStructureOfRank`. -/
theorem isRNASecondaryStructureOfRank_iff (n : ℕ) {l : ℕ} (G : SimpleGraph (Fin l)) :
    IsRNASecondaryStructureOfRank n G ↔
      (∀ a b : Fin l, IsPBond a b → G.Adj a b) ∧
        (∀ a b : Fin l, G.Adj a b → IsPBond a b ∨ (n : ℤ) < |(a.1 : ℤ) - (b.1 : ℤ)|) ∧
        (∀ a b₁ b₂ : Fin l, IsHBondOfRank n G a b₁ → IsHBondOfRank n G a b₂ → b₁ = b₂) ∧
        (∀ a b c d : Fin l,
          IsHBondOfRank n G a b → IsHBondOfRank n G c d → a < c → c < b → a < d ∧ d < b) := by
  rfl

/-- Decidability of `IsRNASecondaryStructureOfRank` when `G.Adj` is decidable. -/
scoped instance instDecidableIsRNASecondaryStructureOfRank (n : ℕ) {l : ℕ}
    (G : SimpleGraph (Fin l)) [DecidableRel G.Adj] :
    Decidable (IsRNASecondaryStructureOfRank n G) :=
  let d1 : Decidable (∀ a b : Fin l, IsPBond a b → G.Adj a b) := inferInstance
  let d2 : Decidable (∀ a b : Fin l,
    G.Adj a b → IsPBond a b ∨ (n : ℤ) < |(a.1 : ℤ) - (b.1 : ℤ)|) := inferInstance
  let d3 : Decidable (∀ a b₁ b₂ : Fin l,
    IsHBondOfRank n G a b₁ → IsHBondOfRank n G a b₂ → b₁ = b₂) := inferInstance
  let d4 : Decidable (∀ a b c d : Fin l,
    IsHBondOfRank n G a b → IsHBondOfRank n G c d → a < c → c < b → a < d ∧ d < b) :=
    inferInstance
  @decidable_of_iff _ _ (isRNASecondaryStructureOfRank_iff n G).symm
    (@instDecidableAnd _ _ d1 (@instDecidableAnd _ _ d2 (@instDecidableAnd _ _ d3 d4)))

/-- Waterman's RNA secondary structure predicate on `SimpleGraph (Fin l)` (rank `1`). -/
def IsRNASecondaryStructure {l : ℕ} (G : SimpleGraph (Fin l)) : Prop :=
  IsRNASecondaryStructureOfRank 1 G

@[simp, grind =]
theorem isRNASecondaryStructure_iff_rank_one {l : ℕ} (G : SimpleGraph (Fin l)) :
    IsRNASecondaryStructure G ↔ IsRNASecondaryStructureOfRank 1 G := by
  rfl

/-- Three-clause characterization of `IsRNASecondaryStructure`: at rank `1`, every edge of a
loopless graph automatically satisfies `IsPBond a b ∨ 1 < |(a : ℤ) - (b : ℤ)|`. -/
theorem isRNASecondaryStructure_iff {l : ℕ} (G : SimpleGraph (Fin l)) :
    IsRNASecondaryStructure G ↔
      (∀ a b : Fin l, IsPBond a b → G.Adj a b) ∧
        (∀ a b₁ b₂ : Fin l, IsHBond G a b₁ → IsHBond G a b₂ → b₁ = b₂) ∧
        (∀ a b c d : Fin l, IsHBond G a b → IsHBond G c d → a < c → c < b → a < d ∧ d < b) := by
  rw [isRNASecondaryStructure_iff_rank_one, isRNASecondaryStructureOfRank_iff]
  refine ⟨fun ⟨h1, _, h3, h4⟩ ↦ ⟨h1, h3, h4⟩, fun ⟨h1, h3, h4⟩ ↦ ⟨h1, fun a b hab ↦ ?_, h3, h4⟩⟩
  have hne : a.1 ≠ b.1 := fun heq ↦ G.ne_of_adj hab (Fin.ext heq)
  rw [isPBond_iff, abs_sub_eq_one_iff_nat, lt_abs_sub_iff_nat]
  omega

/-- Decidability of `IsRNASecondaryStructure` when `G.Adj` is decidable. -/
scoped instance instDecidableIsRNASecondaryStructure {l : ℕ} (G : SimpleGraph (Fin l))
    [DecidableRel G.Adj] : Decidable (IsRNASecondaryStructure G) :=
  decidable_of_iff _ (isRNASecondaryStructure_iff_rank_one G).symm

/-- The type of Waterman RNA secondary structures on `l` nucleotides `{0, ..., l - 1}`. -/
abbrev RNASecondaryStructure (l : ℕ) : Type :=
  { G : SimpleGraph (Fin l) // IsRNASecondaryStructure G }

/-- Under uniqueness of `h`-bonds at each vertex, strict noncrossing of `h`-bonds is equivalent
to non-strict `a ≤ d ∧ d ≤ b` across all edges of `G`. -/
theorem noncrossing_isHBond_iff_nonStrict_adj {l : ℕ} {G : SimpleGraph (Fin l)}
    (huniq : ∀ a b₁ b₂ : Fin l, IsHBond G a b₁ → IsHBond G a b₂ → b₁ = b₂) :
    (∀ a b c d : Fin l, IsHBond G a b → IsHBond G c d → a < c → c < b → a < d ∧ d < b) ↔
      (∀ a b c d : Fin l, G.Adj a b → G.Adj c d → a < c → c < b → a ≤ d ∧ d ≤ b) := by
  refine ⟨fun hh a b c d hab hcd hac hcb ↦ ?_, fun he a b c d hab hcd hac hcb ↦ ?_⟩
  · have hac' : a.1 < c.1 := hac
    have hcb' : c.1 < b.1 := hcb
    have habH : IsHBond G a b :=
      (isHBond_iff G a b).mpr ⟨hab, (lt_abs_sub_iff_nat 1 a.1 b.1).mpr (by omega)⟩
    have hne : c.1 ≠ d.1 := fun heq ↦ G.ne_of_adj hcd (Fin.ext heq)
    by_cases hh' : (1 : ℤ) < |(c.1 : ℤ) - (d.1 : ℤ)|
    · obtain ⟨h1, h2⟩ := hh a b c d habH ((isHBond_iff G c d).mpr ⟨hcd, hh'⟩) hac hcb
      exact ⟨h1.le, h2.le⟩
    · rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, lt_abs_sub_iff_nat] at hh'
      exact ⟨Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega)⟩
  · have hab' := (isHBond_iff G a b).mp hab
    have hcd' := (isHBond_iff G c d).mp hcd
    obtain ⟨had, hdb⟩ := he a b c d hab'.1 hcd'.1 hac hcb
    refine ⟨lt_of_le_of_ne had ?_, lt_of_le_of_ne hdb ?_⟩
    · rintro rfl; exact hcb.ne (huniq a c b hcd.symm hab)
    · rintro rfl; exact hac.ne (huniq _ a c hab.symm hcd.symm)

/-- Equivalent characterization of `IsRNASecondaryStructure` using non-strict noncrossing on all
graph edges. -/
theorem isRNASecondaryStructure_iff_nonStrict_adj {l : ℕ} (G : SimpleGraph (Fin l)) :
    IsRNASecondaryStructure G ↔
      (∀ a b : Fin l, IsPBond a b → G.Adj a b) ∧
        (∀ a b₁ b₂ : Fin l, IsHBond G a b₁ → IsHBond G a b₂ → b₁ = b₂) ∧
        (∀ a b c d : Fin l, G.Adj a b → G.Adj c d → a < c → c < b → a ≤ d ∧ d ≤ b) := by
  rw [isRNASecondaryStructure_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun huniq ↦
    noncrossing_isHBond_iff_nonStrict_adj huniq

/-- Applying strict `a < d ∧ d < b` literally to all graph edges (including backbone `p`-bonds)
refutes every graph containing backbone `p`-bonds and at least one `h`-bond. -/
theorem not_strict_adj_noncrossing_of_exists_isHBond {l : ℕ} {G : SimpleGraph (Fin l)}
    (hp : ∀ a b : Fin l, IsPBond a b → G.Adj a b) (hh : ∃ a b : Fin l, IsHBond G a b) :
    ¬ (∀ a b c d : Fin l, G.Adj a b → G.Adj c d → a < c → c < b → a < d ∧ d < b) := by
  rintro hstrict
  obtain ⟨a₀, b₀, hab₀⟩ := hh
  obtain ⟨hab₀_adj, hab₀_dist⟩ := (isHBond_iff G a₀ b₀).mp hab₀
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, lt_abs_sub_iff_nat] at hab₀_dist
  have hwlog : ∃ a b : Fin l, G.Adj a b ∧ a.1 + 2 ≤ b.1 := by
    rcases hab₀_dist with hle | hle
    · exact ⟨a₀, b₀, hab₀_adj, hle⟩
    · exact ⟨b₀, a₀, hab₀_adj.symm, hle⟩
  obtain ⟨a, b, hab, hdist⟩ := hwlog
  let c : Fin l := ⟨b.1 - 1, by omega⟩
  have hcd : G.Adj c b :=
    hp c b ((isPBond_iff c b).mpr ((abs_sub_eq_one_iff_nat c.1 b.1).mpr (by simp [c]; omega)))
  exact (hstrict a b c b hab hcd (Fin.lt_def.mpr (by simp [c]; omega))
    (Fin.lt_def.mpr (by simp [c]; omega))).2.false

/-- Antitonicity of rank-`n` RNA secondary structures for `1 ≤ n₁ ≤ n₂`. -/
theorem IsRNASecondaryStructureOfRank.antitone {n₁ n₂ l : ℕ} {G : SimpleGraph (Fin l)}
    (hn₁ : 1 ≤ n₁) (h : n₁ ≤ n₂) (hG : IsRNASecondaryStructureOfRank n₂ G) :
    IsRNASecondaryStructureOfRank n₁ G := by
  rw [isRNASecondaryStructureOfRank_iff] at hG ⊢
  obtain ⟨hp, hedge, huniq, hnc⟩ := hG
  have hiff : ∀ x y : Fin l, IsHBondOfRank n₁ G x y ↔ IsHBondOfRank n₂ G x y := fun x y ↦ by
    simp only [isHBondOfRank_iff]
    refine ⟨fun ⟨hxy, hd⟩ ↦ ⟨hxy, ?_⟩, fun ⟨hxy, hd⟩ ↦ ⟨hxy, by omega⟩⟩
    rcases hedge x y hxy with hpb | hd₂
    · rw [isPBond_iff] at hpb; omega
    · exact hd₂
  exact ⟨hp, fun x y hxy ↦ (hedge x y hxy).imp_right fun hd ↦ by omega,
    fun a b₁ b₂ h1 h2 ↦ huniq a b₁ b₂ ((hiff a b₁).mp h1) ((hiff a b₂).mp h2),
    fun a b c d hab hcd ↦ hnc a b c d ((hiff a b).mp hab) ((hiff c d).mp hcd)⟩

/-- Decreasing set-inclusion family `{G | IsRNASecondaryStructureOfRank n G}` for
`1 ≤ n₁ ≤ n₂`. -/
theorem setOf_isRNASecondaryStructureOfRank_subset {n₁ n₂ l : ℕ} (hn₁ : 1 ≤ n₁) (h : n₁ ≤ n₂) :
    { G : SimpleGraph (Fin l) | IsRNASecondaryStructureOfRank n₂ G } ⊆
      { G : SimpleGraph (Fin l) | IsRNASecondaryStructureOfRank n₁ G } :=
  fun _ hG ↦ hG.antitone hn₁ h

/-- At `n = 1`, rank-`1` secondary structures coincide with all RNA secondary structures. -/
theorem setOf_isRNASecondaryStructureOfRank_one (l : ℕ) :
    { G : SimpleGraph (Fin l) | IsRNASecondaryStructureOfRank 1 G } =
      { G : SimpleGraph (Fin l) | IsRNASecondaryStructure G } := by
  rfl

/-! ### Peakless Motzkin paths, matched pairs, and explicit bijection -/

/-- A Motzkin path `ω` of length `p` is peakless if an `.up` step is never immediately followed
by a `.down` step. -/
def IsPeaklessPath {p j l : ℕ} (ω : Combinatorics.MotzkinPath p j l) : Prop :=
  ∀ (t : Fin p) (ht : (t : ℕ) + 1 < p),
    ¬ (ω.step t = .up ∧ ω.step ⟨(t : ℕ) + 1, ht⟩ = .down)

@[simp, grind =]
theorem isPeaklessPath_iff {p j l : ℕ} (ω : Combinatorics.MotzkinPath p j l) :
    IsPeaklessPath ω ↔
      ∀ (t : Fin p) (ht : (t : ℕ) + 1 < p),
        ¬ (ω.step t = .up ∧ ω.step ⟨(t : ℕ) + 1, ht⟩ = .down) := by
  rfl

/-- Decidability of `IsPeaklessPath`. -/
scoped instance instDecidableIsPeaklessPath {p j l : ℕ} (ω : Combinatorics.MotzkinPath p j l) :
    Decidable (IsPeaklessPath ω) :=
  decidable_of_iff
    (∀ t : Fin p, if ht : (t : ℕ) + 1 < p then
      ¬ (ω.step t = .up ∧ ω.step ⟨(t : ℕ) + 1, ht⟩ = .down) else True)
    (by rw [isPeaklessPath_iff]; exact forall_congr' fun t ↦ by split_ifs with ht <;> simp [ht])

/-- The type of peakless Motzkin excursions of length `l` starting and ending at height `0`. -/
abbrev PeaklessMotzkinPath (l : ℕ) : Type :=
  { ω : Combinatorics.MotzkinPath l 0 0 // IsPeaklessPath ω }

/-- Constructs a `MotzkinPath p j l` from explicit step and height functions satisfying the
step-transition relation at every index. -/
def motzkinOfStepHeight :
    {p j l : ℕ} → (s : Fin p → Combinatorics.MotzkinStep) → (h : Fin (p + 1) → ℕ) →
      h 0 = j → h (Fin.last p) = l →
      (∀ t : Fin p, (s t).nextHeight? (h t.castSucc) = some (h t.succ)) →
      Combinatorics.MotzkinPath p j l
  | 0, j, _, _, _, h0, hlast, _ => h0.symm.trans hlast ▸ .nil j
  | _ + 1, _, _, s, h, h0, hlast, hstep =>
    .cons (s 0) (h0 ▸ hstep 0)
      (motzkinOfStepHeight (fun i ↦ s i.succ) (fun i ↦ h i.succ) rfl hlast fun i ↦ hstep i.succ)

/-- Step `t` of `motzkinOfStepHeight s h h0 hlast hstep` equals `s t`. -/
@[simp]
theorem step_motzkinOfStepHeight :
    ∀ {p j l : ℕ} (s : Fin p → Combinatorics.MotzkinStep) (h : Fin (p + 1) → ℕ)
      (h0 : h 0 = j) (hlast : h (Fin.last p) = l)
      (hstep : ∀ t : Fin p, (s t).nextHeight? (h t.castSucc) = some (h t.succ)) (t : Fin p),
      (motzkinOfStepHeight s h h0 hlast hstep).step t = s t
  | 0, _, _, _, _, _, _, _, t => t.elim0
  | _ + 1, _, _, s, h, _, hlast, hstep, t =>
    Fin.cases rfl (fun i ↦ step_motzkinOfStepHeight (fun k ↦ s k.succ) (fun k ↦ h k.succ)
      rfl hlast (fun k ↦ hstep k.succ) i) t

/-- Height `t` of `motzkinOfStepHeight s h h0 hlast hstep` equals `h t`. -/
@[simp]
theorem height_motzkinOfStepHeight :
    ∀ {p j l : ℕ} (s : Fin p → Combinatorics.MotzkinStep) (h : Fin (p + 1) → ℕ)
      (h0 : h 0 = j) (hlast : h (Fin.last p) = l)
      (hstep : ∀ t : Fin p, (s t).nextHeight? (h t.castSucc) = some (h t.succ))
      (t : Fin (p + 1)),
      (motzkinOfStepHeight s h h0 hlast hstep).height t = h t
  | 0, _, _, _, _, h0, hlast, _, t => by
    have ht : t = 0 := Fin.ext (by omega)
    subst ht; cases h0.symm.trans hlast; exact h0.symm
  | _ + 1, _, _, s, h, h0, hlast, hstep, t =>
    Fin.cases h0.symm (fun i ↦ height_motzkinOfStepHeight (fun k ↦ s k.succ) (fun k ↦ h k.succ)
      rfl hlast (fun k ↦ hstep k.succ) i) t

/-- Consecutive height increments of a Motzkin path determined by `.up`, `.level`, and `.down`
steps. -/
theorem step_height_eq {p j l : ℕ} (ω : Combinatorics.MotzkinPath p j l) (t : Fin p) :
    (ω.step t = .up → ω.height t.succ = ω.height t.castSucc + 1) ∧
      (ω.step t = .level → ω.height t.succ = ω.height t.castSucc) ∧
      (ω.step t = .down → ω.height t.castSucc = ω.height t.succ + 1) := by
  have h := ω.nextHeight?_height_castSucc t
  cases hs : ω.step t with
  | up => rw [hs] at h; injection h with h'; exact ⟨fun _ ↦ h'.symm, by simp, by simp⟩
  | level => rw [hs] at h; injection h with h'; exact ⟨by simp, fun _ ↦ h'.symm, by simp⟩
  | down =>
    rw [hs] at h
    cases hh : ω.height t.castSucc with
    | zero => rw [hh] at h; simp at h
    | succ m => rw [hh] at h; injection h with h'; exact ⟨by simp, by simp, fun _ ↦ h' ▸ rfl⟩

private noncomputable def rnaStep {l : ℕ} (G : SimpleGraph (Fin l)) (i : Fin l) :
    Combinatorics.MotzkinStep := by
  classical
  exact if ∃ j : Fin l, i < j ∧ IsHBond G i j then .up
    else if ∃ j : Fin l, j < i ∧ IsHBond G j i then .down
    else .level

private noncomputable def openHBonds {l : ℕ} (G : SimpleGraph (Fin l)) (t : ℕ) :
    Finset (Fin l × Fin l) := by
  classical
  exact Finset.univ.filter fun p : Fin l × Fin l ↦
    p.1.1 < t ∧ t ≤ p.2.1 ∧ IsHBond G p.1 p.2

private theorem not_up_and_down_of_huniq {l : ℕ} {G : SimpleGraph (Fin l)}
    (huniq : ∀ a b₁ b₂ : Fin l, IsHBond G a b₁ → IsHBond G a b₂ → b₁ = b₂) (i : Fin l)
    {j₁ j₂ : Fin l} (h₁ : i < j₁ ∧ IsHBond G i j₁) (h₂ : j₂ < i ∧ IsHBond G j₂ i) : False := by
  have heq := huniq i j₁ j₂ h₁.2 h₂.2.symm
  subst heq; exact (lt_trans h₂.1 h₁.1).false

private theorem rnaStep_nextHeight {l : ℕ} {G : SimpleGraph (Fin l)}
    (hG : IsRNASecondaryStructure G) (i : Fin l) :
    (rnaStep G i).nextHeight? (openHBonds G i.1).card =
      some (openHBonds G (i.1 + 1)).card := by
  classical
  obtain ⟨_, huniq, _⟩ := (isRNASecondaryStructure_iff G).mp hG
  let core : Finset (Fin l × Fin l) := Finset.univ.filter fun p : Fin l × Fin l ↦
    p.1.1 < i.1 ∧ i.1 + 1 ≤ p.2.1 ∧ IsHBond G p.1 p.2
  have hS0_eq : ∀ (hno : ¬ ∃ j : Fin l, j < i ∧ IsHBond G j i), openHBonds G i.1 = core := by
    intro hno; ext ⟨x, y⟩; simp only [openHBonds, core, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨hx, hy, hxy⟩ ↦ ⟨hx, ?_, hxy⟩, fun ⟨hx, hy, hxy⟩ ↦ ⟨hx, by omega, hxy⟩⟩
    rcases eq_or_lt_of_le hy with heq | hlt
    · exact (hno ⟨x, Fin.lt_def.mpr hx, Fin.ext heq.symm ▸ hxy⟩).elim
    · omega
  have hS1_eq : ∀ (hno : ¬ ∃ j : Fin l, i < j ∧ IsHBond G i j),
      openHBonds G (i.1 + 1) = core := by
    intro hno; ext ⟨x, y⟩; simp only [openHBonds, core, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨hx, hy, hxy⟩ ↦ ⟨?_, hy, hxy⟩, fun ⟨hx, hy, hxy⟩ ↦ ⟨by omega, hy, hxy⟩⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hx) with hlt | heq
    · exact hlt
    · exact (hno ⟨y, Fin.lt_def.mpr hy, Fin.ext heq ▸ hxy⟩).elim
  unfold rnaStep
  split_ifs with hup hdn
  · obtain ⟨j, hij, hbond⟩ := hup
    have hno : ¬ ∃ j' : Fin l, j' < i ∧ IsHBond G j' i :=
      fun ⟨_, hj'i, hb'⟩ ↦ not_up_and_down_of_huniq huniq i ⟨hij, hbond⟩ ⟨hj'i, hb'⟩
    have hS1 : openHBonds G (i.1 + 1) = insert (i, j) core := by
      ext ⟨x, y⟩; simp only [openHBonds, core, mem_insert, mem_filter, mem_univ, true_and,
        Prod.mk.injEq]
      refine ⟨fun ⟨hx, hy, hxy⟩ ↦ ?_, ?_⟩
      · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hx) with hlt | heq
        · exact Or.inr ⟨hlt, hy, hxy⟩
        · have hxi : x = i := Fin.ext heq
          subst hxi; exact Or.inl ⟨rfl, huniq x y j hxy hbond⟩
      · rintro (⟨rfl, rfl⟩ | ⟨hx, hy, hxy⟩)
        · exact ⟨Nat.lt_succ_self _, hij, hbond⟩
        · exact ⟨by omega, hy, hxy⟩
    rw [hS0_eq hno, hS1, card_insert_of_notMem (by simp [core])]; rfl
  · obtain ⟨j, hji, hbond⟩ := hdn
    have hS0 : openHBonds G i.1 = insert (j, i) core := by
      ext ⟨x, y⟩; simp only [openHBonds, core, mem_insert, mem_filter, mem_univ, true_and,
        Prod.mk.injEq]
      refine ⟨fun ⟨hx, hy, hxy⟩ ↦ ?_, ?_⟩
      · rcases eq_or_lt_of_le hy with heq | hlt
        · have hyi : y = i := Fin.ext heq.symm
          subst hyi; exact Or.inl ⟨huniq y x j hxy.symm hbond.symm, rfl⟩
        · exact Or.inr ⟨hx, hlt, hxy⟩
      · rintro (⟨rfl, rfl⟩ | ⟨hx, hy, hxy⟩)
        · exact ⟨hji, le_rfl, hbond⟩
        · exact ⟨hx, by omega, hxy⟩
    rw [hS0, hS1_eq hup, card_insert_of_notMem (by simp [core])]; rfl
  · rw [hS0_eq hdn, hS1_eq hup]; rfl

private theorem rnaStep_eq_iff {l : ℕ} {G : SimpleGraph (Fin l)}
    (hG : IsRNASecondaryStructure G) (i : Fin l) :
    (rnaStep G i = .up ↔ ∃ j : Fin l, i < j ∧ IsHBond G i j) ∧
      (rnaStep G i = .down ↔ ∃ j : Fin l, j < i ∧ IsHBond G j i) ∧
      (rnaStep G i = .level ↔ ∀ j : Fin l, ¬ IsHBond G i j) := by
  obtain ⟨_, huniq, _⟩ := (isRNASecondaryStructure_iff G).mp hG
  unfold rnaStep
  refine ⟨?_, ?_, ?_⟩
  · split_ifs with h1 h2
    · exact iff_of_true rfl h1
    · exact iff_of_false (by decide) h1
    · exact iff_of_false (by decide) h1
  · split_ifs with h1 h2
    · obtain ⟨j₁, hj₁⟩ := h1
      exact iff_of_false (by decide) fun ⟨j₂, hj₂⟩ ↦ not_up_and_down_of_huniq huniq i hj₁ hj₂
    · exact iff_of_true rfl h2
    · exact iff_of_false (by decide) h2
  · split_ifs with h1 h2
    · obtain ⟨j, _, hj⟩ := h1
      exact iff_of_false (by decide) fun h ↦ h j hj
    · obtain ⟨j, _, hj⟩ := h2
      exact iff_of_false (by decide) fun h ↦ h j hj.symm
    · refine iff_of_true rfl fun j hj ↦ ?_
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact h1 ⟨j, hlt, hj⟩
      · exact G.ne_of_adj ((isHBond_iff G i i).mp hj).1 rfl
      · exact h2 ⟨j, hgt, hj.symm⟩

private noncomputable def rnaToPath {l : ℕ} (G : RNASecondaryStructure l) :
    PeaklessMotzkinPath l := by
  refine ⟨motzkinOfStepHeight (rnaStep G.1) (fun t ↦ (openHBonds G.1 t.1).card)
    (by simp [openHBonds])
    (by
      have hemp : openHBonds G.1 l = ∅ := by ext ⟨x, y⟩; simp [openHBonds]
      simp [hemp])
    (fun t ↦ rnaStep_nextHeight G.2 t), ?_⟩
  rw [isPeaklessPath_iff]
  intro t ht ⟨h1, h2⟩
  rw [step_motzkinOfStepHeight] at h1 h2
  obtain ⟨_, _, hnc⟩ := (isRNASecondaryStructure_iff G.1).mp G.2
  let i' : Fin l := ⟨t.1 + 1, ht⟩
  obtain ⟨b, hib, hb⟩ := (rnaStep_eq_iff G.2 t).1.mp h1
  obtain ⟨a, hai', ha⟩ := (rnaStep_eq_iff G.2 i').2.1.mp h2
  obtain ⟨_, hb_dist⟩ := (isHBond_iff G.1 t b).mp hb
  obtain ⟨_, ha_dist⟩ := (isHBond_iff G.1 a i').mp ha
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, lt_abs_sub_iff_nat] at hb_dist ha_dist
  have hai : a < t :=
    Fin.lt_def.mpr (by have : a.1 < i'.1 := hai'; simp [i'] at this ha_dist; omega)
  have hi'b : i' < b :=
    Fin.lt_def.mpr (by have : t.1 < b.1 := hib; simp [i'] at hb_dist ⊢; omega)
  exact (lt_trans (hnc a i' t b ha hb hai (Fin.lt_def.mpr (Nat.lt_succ_self _))).2 hi'b).false

/-- Indices `a < b` in a Motzkin excursion `ω` form a matched `.up`/`.down` pair when step `a`
is `.up`, step `b` is `.down`, their intermediate endpoint heights `ω.height a.succ` and
`ω.height b.castSucc` coincide, and `ω` never drops below `ω.height a.succ` in between. -/
def IsMatchedPair {l : ℕ} (ω : Combinatorics.MotzkinPath l 0 0) (a b : Fin l) : Prop :=
  a < b ∧ ω.step a = .up ∧ ω.step b = .down ∧ ω.height a.succ = ω.height b.castSucc ∧
    ∀ k : Fin (l + 1), a.succ ≤ k → k ≤ b.castSucc → ω.height a.succ ≤ ω.height k

@[simp, grind =]
theorem isMatchedPair_iff {l : ℕ} (ω : Combinatorics.MotzkinPath l 0 0) (a b : Fin l) :
    IsMatchedPair ω a b ↔
      a < b ∧ ω.step a = .up ∧ ω.step b = .down ∧ ω.height a.succ = ω.height b.castSucc ∧
        ∀ k : Fin (l + 1), a.succ ≤ k → k ≤ b.castSucc → ω.height a.succ ≤ ω.height k := by
  rfl

/-- Right-endpoint uniqueness of a matched `.up`/`.down` pair. -/
theorem matchedPair_right_unique {l : ℕ} {ω : Combinatorics.MotzkinPath l 0 0}
    {a b₁ b₂ : Fin l} (h₁ : IsMatchedPair ω a b₁) (h₂ : IsMatchedPair ω a b₂) : b₁ = b₂ := by
  rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · have hle := h₂.2.2.2.2 b₁.succ (Fin.succ_le_succ_iff.mpr h₁.1.le)
      (Fin.succ_le_castSucc_iff.mpr hlt)
    have := (step_height_eq ω b₁).2.2 h₁.2.2.1; have := h₁.2.2.2.1; omega
  · rfl
  · have hle := h₁.2.2.2.2 b₂.succ (Fin.succ_le_succ_iff.mpr h₂.1.le)
      (Fin.succ_le_castSucc_iff.mpr hgt)
    have := (step_height_eq ω b₂).2.2 h₂.2.2.1; have := h₂.2.2.2.1; omega

/-- Left-endpoint uniqueness of a matched `.up`/`.down` pair. -/
theorem matchedPair_left_unique {l : ℕ} {ω : Combinatorics.MotzkinPath l 0 0}
    {a₁ a₂ b : Fin l} (h₁ : IsMatchedPair ω a₁ b) (h₂ : IsMatchedPair ω a₂ b) : a₁ = a₂ := by
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · have hle := h₁.2.2.2.2 a₂.castSucc (Fin.succ_le_castSucc_iff.mpr hlt)
      (Fin.castSucc_le_castSucc_iff.mpr h₂.1.le)
    have := (step_height_eq ω a₂).1 h₂.2.1; have := h₁.2.2.2.1; have := h₂.2.2.2.1; omega
  · rfl
  · have hle := h₂.2.2.2.2 a₁.castSucc (Fin.succ_le_castSucc_iff.mpr hgt)
      (Fin.castSucc_le_castSucc_iff.mpr h₁.1.le)
    have := (step_height_eq ω a₁).1 h₁.2.1; have := h₁.2.2.2.1; have := h₂.2.2.2.1; omega

/-- Every `.up` step in a Motzkin excursion has a matched `.down` partner to its right. -/
theorem exists_matchedPair_of_step_up {l : ℕ} (ω : Combinatorics.MotzkinPath l 0 0)
    {a : Fin l} (ha : ω.step a = .up) : ∃ b : Fin l, IsMatchedPair ω a b := by
  have hup := (step_height_eq ω a).1 ha
  let h := ω.height a.castSucc
  let S : Finset (Fin (l + 1)) := Finset.univ.filter fun k ↦ a.succ < k ∧ ω.height k ≤ h
  have hlast_lt : a.succ < Fin.last l :=
    lt_of_le_of_ne (Fin.le_last _) fun heq ↦ by
      have := congrArg ω.height heq; rw [ω.height_last] at this; omega
  have hne : S.Nonempty := ⟨Fin.last l, by simp [S, hlast_lt]⟩
  have hk₀_mem : S.min' hne ∈ S := Finset.min'_mem S hne
  simp only [S, mem_filter, mem_univ, true_and] at hk₀_mem
  have hk₀_ne : S.min' hne ≠ 0 := fun h0 ↦ Fin.not_lt_zero _ (h0 ▸ hk₀_mem.1)
  obtain ⟨b, hb_eq⟩ := Fin.eq_succ_of_ne_zero hk₀_ne
  have hab : a < b := Fin.succ_lt_succ_iff.mp (hb_eq ▸ hk₀_mem.1)
  have hmin : ∀ k : Fin (l + 1), a.succ ≤ k → k ≤ b.castSucc → h + 1 ≤ ω.height k := by
    intro k hak hkb
    rcases eq_or_lt_of_le hak with rfl | hlt
    · omega
    · by_contra hcontra
      have hkS : k ∈ S := by simp [S, hlt]; omega
      exact not_le_of_gt (hb_eq ▸ Fin.le_castSucc_iff.mp hkb) (Finset.min'_le S k hkS)
  have hbc : h + 1 ≤ ω.height b.castSucc :=
    hmin b.castSucc (Fin.succ_le_castSucc_iff.mpr hab) le_rfl
  have hb_le : ω.height b.succ ≤ h := hb_eq ▸ hk₀_mem.2
  have hstep_b := step_height_eq ω b
  cases hs : ω.step b with
  | up => have := hstep_b.1 hs; omega
  | level => have := hstep_b.2.1 hs; omega
  | down =>
    have := hstep_b.2.2 hs
    exact ⟨b, hab, ha, hs, by omega, fun k hak hkb ↦ by have := hmin k hak hkb; omega⟩

/-- Every `.down` step in a Motzkin excursion has a matched `.up` partner to its left. -/
theorem exists_matchedPair_of_step_down {l : ℕ} (ω : Combinatorics.MotzkinPath l 0 0)
    {b : Fin l} (hb : ω.step b = .down) : ∃ a : Fin l, IsMatchedPair ω a b := by
  have hdn := (step_height_eq ω b).2.2 hb
  let h := ω.height b.succ
  let S : Finset (Fin (l + 1)) := Finset.univ.filter fun k ↦ k < b.castSucc ∧ ω.height k ≤ h
  have h0_lt : (0 : Fin (l + 1)) < b.castSucc :=
    lt_of_le_of_ne (Fin.zero_le _) fun heq ↦ by
      have := congrArg ω.height heq.symm; rw [ω.height_zero] at this; omega
  have hne : S.Nonempty := ⟨0, by simp [S, h0_lt]⟩
  have hk₀_mem : S.max' hne ∈ S := Finset.max'_mem S hne
  simp only [S, mem_filter, mem_univ, true_and] at hk₀_mem
  have hk₀_ne : S.max' hne ≠ Fin.last l :=
    ne_of_lt (lt_of_lt_of_le hk₀_mem.1 (Fin.le_last _))
  obtain ⟨a, ha_eq⟩ := Fin.eq_castSucc_of_ne_last hk₀_ne
  have hab : a < b := Fin.castSucc_lt_castSucc_iff.mp (ha_eq.symm ▸ hk₀_mem.1)
  have hmax : ∀ k : Fin (l + 1), a.succ ≤ k → k ≤ b.castSucc → h + 1 ≤ ω.height k := by
    intro k hak hkb
    rcases eq_or_lt_of_le hkb with rfl | hlt
    · omega
    · by_contra hcontra
      have hkS : k ∈ S := by simp [S, hlt]; omega
      exact not_le_of_gt (ha_eq ▸ Fin.castSucc_lt_iff_succ_le.mpr hak) (Finset.le_max' S k hkS)
  have has : h + 1 ≤ ω.height a.succ :=
    hmax a.succ le_rfl (Fin.succ_le_castSucc_iff.mpr hab)
  have ha_le : ω.height a.castSucc ≤ h := ha_eq.symm ▸ hk₀_mem.2
  have hstep_a := step_height_eq ω a
  cases hs : ω.step a with
  | down => have := hstep_a.2.2 hs; omega
  | level => have := hstep_a.2.1 hs; omega
  | up =>
    have := hstep_a.1 hs
    exact ⟨a, hab, hs, hb, by omega, fun k hak hkb ↦ by have := hmax k hak hkb; omega⟩

private theorem matchedPair_noncrossing {l : ℕ} {ω : Combinatorics.MotzkinPath l 0 0}
    {a₁ b₁ a₂ b₂ : Fin l} (h₁ : IsMatchedPair ω a₁ b₁) (h₂ : IsMatchedPair ω a₂ b₂)
    (hac : a₁ < a₂) (hcb : a₂ < b₁) : b₂ < b₁ := by
  rcases lt_trichotomy b₂ b₁ with hlt | rfl | hgt
  · exact hlt
  · exact (hac.ne (matchedPair_left_unique h₁ h₂)).elim
  · have h1 := h₁.2.2.2.2 a₂.castSucc (Fin.succ_le_castSucc_iff.mpr hac)
      (Fin.castSucc_le_castSucc_iff.mpr hcb.le)
    have hup := (step_height_eq ω a₂).1 h₂.2.1
    have h2 := h₂.2.2.2.2 b₁.castSucc (Fin.succ_le_castSucc_iff.mpr hcb)
      (Fin.castSucc_le_castSucc_iff.mpr hgt.le)
    have := h₁.2.2.2.1; omega

private def pathToGraph {l : ℕ} (ω : PeaklessMotzkinPath l) : SimpleGraph (Fin l) where
  Adj x y := IsPBond x y ∨ IsMatchedPair ω.1 x y ∨ IsMatchedPair ω.1 y x
  symm := ⟨fun _ _ h ↦ h.elim (Or.inl ∘ IsPBond.symm)
    fun hm ↦ hm.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun hp ↦ hp.ne rfl)
    fun hm ↦ hm.elim (fun h1 ↦ h1.1.ne rfl) (fun h2 ↦ h2.1.ne rfl)⟩

/-- In a peakless Motzkin excursion, matched `.up`/`.down` endpoints lie at distance `≥ 2`. -/
theorem matchedPair_dist_two_le {l : ℕ} (ω : PeaklessMotzkinPath l) {a b : Fin l}
    (hm : IsMatchedPair ω.1 a b) : a.1 + 2 ≤ b.1 := by
  have hlt : a.1 < b.1 := hm.1
  by_contra hle
  have heq : a.1 + 1 = b.1 := by omega
  have hb : (⟨a.1 + 1, heq ▸ b.2⟩ : Fin l) = b := Fin.ext heq
  exact (isPeaklessPath_iff ω.1).mp ω.2 a (heq ▸ b.2) ⟨hm.2.1, hb.symm ▸ hm.2.2.1⟩

private theorem isHBond_pathToGraph_iff {l : ℕ} (ω : PeaklessMotzkinPath l) (x y : Fin l) :
    IsHBond (pathToGraph ω) x y ↔ IsMatchedPair ω.1 x y ∨ IsMatchedPair ω.1 y x := by
  rw [isHBond_iff, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, lt_abs_sub_iff_nat]
  refine ⟨fun ⟨hadj, hdist⟩ ↦ ?_, fun hm ↦ ⟨Or.inr hm, ?_⟩⟩
  · rcases hadj with hp | hm
    · rw [isPBond_iff, abs_sub_eq_one_iff_nat] at hp; omega
    · exact hm
  · rcases hm with hxy | hyx
    · have := matchedPair_dist_two_le ω hxy; omega
    · have := matchedPair_dist_two_le ω hyx; omega

private def pathToRNA {l : ℕ} (ω : PeaklessMotzkinPath l) : RNASecondaryStructure l := by
  refine ⟨pathToGraph ω, (isRNASecondaryStructure_iff _).mpr ⟨fun _ _ hp ↦ Or.inl hp, ?_, ?_⟩⟩
  · intro a b₁ b₂ h₁ h₂
    rw [isHBond_pathToGraph_iff] at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact matchedPair_right_unique h₁ h₂
    · have := h₁.2.1; have := h₂.2.2.1; simp_all
    · have := h₁.2.2.1; have := h₂.2.1; simp_all
    · exact matchedPair_left_unique h₁ h₂
  · intro a b c d hab hcd hac hcb
    have hab_lt : a < b := lt_trans hac hcb
    rw [isHBond_pathToGraph_iff] at hab hcd
    have hm_ab : IsMatchedPair ω.1 a b := hab.resolve_right fun h ↦ lt_asymm hab_lt h.1
    rcases hcd with hm_cd | hm_dc
    · exact ⟨lt_trans hac hm_cd.1, matchedPair_noncrossing hm_ab hm_cd hac hcb⟩
    · refine ⟨?_, lt_trans hm_dc.1 hcb⟩
      rcases lt_trichotomy d a with hda | rfl | had
      · exact (lt_asymm hcb (matchedPair_noncrossing hm_dc hm_ab hda hac)).elim
      · exact (hcb.ne (matchedPair_right_unique hm_dc hm_ab)).elim
      · exact had

private theorem openHBonds_matchedPair_of_isHBond {l : ℕ} (G : RNASecondaryStructure l)
    {a b : Fin l} (hab : a < b) (hbond : IsHBond G.1 a b) :
    IsMatchedPair (rnaToPath G).1 a b := by
  obtain ⟨_, huniq, hnc⟩ := (isRNASecondaryStructure_iff G.1).mp G.2
  have hstep_a : (rnaToPath G).1.step a = .up := by
    rw [rnaToPath, step_motzkinOfStepHeight]
    exact (rnaStep_eq_iff G.2 a).1.mpr ⟨b, hab, hbond⟩
  have hstep_b : (rnaToPath G).1.step b = .down := by
    rw [rnaToPath, step_motzkinOfStepHeight]
    exact (rnaStep_eq_iff G.2 b).2.1.mpr ⟨a, hab, hbond⟩
  have hsub : ∀ k : Fin (l + 1), a.succ ≤ k → k ≤ b.castSucc →
      openHBonds G.1 (a.1 + 1) ⊆ openHBonds G.1 k.1 := by
    intro k hak hkb ⟨x, y⟩ hxy
    simp only [openHBonds, mem_filter, mem_univ, true_and] at hxy ⊢
    obtain ⟨hx, hy, hxy_bond⟩ := hxy
    have hak' : a.1 + 1 ≤ k.1 := hak
    have hkb' : k.1 ≤ b.1 := hkb
    refine ⟨by omega, ?_, hxy_bond⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hx) with hxa | heq
    · have hby : b < y := (hnc x y a b hxy_bond hbond hxa (Fin.lt_def.mpr hy)).2
      have : b.1 < y.1 := hby; omega
    · have hxa : x = a := Fin.ext heq; subst hxa
      have hyb : y = b := huniq x y b hxy_bond hbond; subst hyb
      exact hkb'
  have heq_b : openHBonds G.1 (a.1 + 1) = openHBonds G.1 b.1 := by
    refine Subset.antisymm (hsub b.castSucc (Fin.succ_le_castSucc_iff.mpr hab) le_rfl) ?_
    intro ⟨x, y⟩ hxy
    simp only [openHBonds, mem_filter, mem_univ, true_and] at hxy ⊢
    obtain ⟨hx, hy, hxy_bond⟩ := hxy
    refine ⟨?_, by have : a.1 < b.1 := hab; omega, hxy_bond⟩
    by_contra hcontra
    have hyb : y < b := (hnc a b x y hbond hxy_bond (Fin.lt_def.mpr (by omega)) hx).2
    have : y.1 < b.1 := hyb; omega
  refine ⟨hab, hstep_a, hstep_b, ?_, fun k hak hkb ↦ ?_⟩
  · simp [rnaToPath, height_motzkinOfStepHeight, heq_b]
  · simp only [rnaToPath, height_motzkinOfStepHeight]
    exact Finset.card_le_card (hsub k hak hkb)

/-- Explicit bijection between Waterman's RNA secondary structures of size `l` and peakless
Motzkin paths of length `l`, sending each base from left to right to `.up` if an `h`-bond starts
there, `.down` if an `h`-bond ends there, and `.level` if it is isolated from `h`-bonds. -/
noncomputable def rnaToPeaklessMotzkinEquiv (l : ℕ) :
    RNASecondaryStructure l ≃ PeaklessMotzkinPath l where
  toFun := rnaToPath
  invFun := pathToRNA
  left_inv G := by
    apply Subtype.ext; ext x y
    obtain ⟨hp, _, _⟩ := (isRNASecondaryStructure_iff G.1).mp G.2
    have hhb : IsHBond (pathToRNA (rnaToPath G)).1 x y ↔ IsHBond G.1 x y := by
      rw [pathToRNA, isHBond_pathToGraph_iff]
      refine ⟨?_, fun h ↦ ?_⟩
      · rintro (hm | hm)
        · have hup : (rnaToPath G).1.step x = .up := hm.2.1
          rw [rnaToPath, step_motzkinOfStepHeight] at hup
          obtain ⟨j, hxj, hbond⟩ := (rnaStep_eq_iff G.2 x).1.mp hup
          exact matchedPair_right_unique hm
            (openHBonds_matchedPair_of_isHBond G hxj hbond) ▸ hbond
        · have hup : (rnaToPath G).1.step y = .up := hm.2.1
          rw [rnaToPath, step_motzkinOfStepHeight] at hup
          obtain ⟨j, hyj, hbond⟩ := (rnaStep_eq_iff G.2 y).1.mp hup
          exact (matchedPair_right_unique hm
            (openHBonds_matchedPair_of_isHBond G hyj hbond) ▸ hbond).symm
      · rcases lt_trichotomy x y with hlt | rfl | hgt
        · exact Or.inl (openHBonds_matchedPair_of_isHBond G hlt h)
        · exact (G.1.ne_of_adj ((isHBond_iff G.1 x x).mp h).1 rfl).elim
        · exact Or.inr (openHBonds_matchedPair_of_isHBond G hgt h.symm)
    refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
    · rcases hadj with hpb | hm
      · exact hp x y hpb
      · exact ((isHBond_iff G.1 x y).mp (hhb.mp ((isHBond_pathToGraph_iff _ x y).mpr hm))).1
    · have hne : x.1 ≠ y.1 := fun heq ↦ G.1.ne_of_adj hadj (Fin.ext heq)
      by_cases h2 : (1 : ℤ) < |(x.1 : ℤ) - (y.1 : ℤ)|
      · exact Or.inr ((isHBond_pathToGraph_iff _ x y).mp (hhb.mpr ((isHBond_iff G.1 x y).mpr
          ⟨hadj, h2⟩)))
      · rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, lt_abs_sub_iff_nat] at h2
        exact Or.inl ((isPBond_iff x y).mpr ((abs_sub_eq_one_iff_nat x.1 y.1).mpr (by omega)))
  right_inv ω := by
    apply Subtype.ext; apply Combinatorics.MotzkinPath.step_injective; funext i
    rw [rnaToPath, step_motzkinOfStepHeight]
    cases hs : ω.1.step i with
    | up =>
      obtain ⟨b, hm⟩ := exists_matchedPair_of_step_up ω.1 hs
      exact (rnaStep_eq_iff (pathToRNA ω).2 i).1.mpr
        ⟨b, hm.1, (isHBond_pathToGraph_iff ω i b).mpr (Or.inl hm)⟩
    | down =>
      obtain ⟨a, hm⟩ := exists_matchedPair_of_step_down ω.1 hs
      exact (rnaStep_eq_iff (pathToRNA ω).2 i).2.1.mpr
        ⟨a, hm.1, (isHBond_pathToGraph_iff ω a i).mpr (Or.inl hm)⟩
    | level =>
      refine (rnaStep_eq_iff (pathToRNA ω).2 i).2.2.mpr fun j hj ↦ ?_
      rw [pathToRNA, isHBond_pathToGraph_iff] at hj
      rcases hj with h1 | h2
      · have := h1.2.1; rw [hs] at this; cases this
      · have := h2.2.2.1; rw [hs] at this; cases this

/-- Step `i` of `rnaToPeaklessMotzkinEquiv l G` is `.up` iff an `h`-bond starts at `i`. -/
theorem rnaToPeaklessMotzkinEquiv_step_eq_up_iff {l : ℕ} (G : RNASecondaryStructure l)
    (i : Fin l) :
    (rnaToPeaklessMotzkinEquiv l G).1.step i = .up ↔ ∃ j : Fin l, i < j ∧ IsHBond G.1 i j := by
  change (rnaToPath G).1.step i = .up ↔ _
  rw [rnaToPath, step_motzkinOfStepHeight]
  exact (rnaStep_eq_iff G.2 i).1

/-- Step `i` of `rnaToPeaklessMotzkinEquiv l G` is `.down` iff an `h`-bond ends at `i`. -/
theorem rnaToPeaklessMotzkinEquiv_step_eq_down_iff {l : ℕ} (G : RNASecondaryStructure l)
    (i : Fin l) :
    (rnaToPeaklessMotzkinEquiv l G).1.step i = .down ↔ ∃ j : Fin l, j < i ∧ IsHBond G.1 j i := by
  change (rnaToPath G).1.step i = .down ↔ _
  rw [rnaToPath, step_motzkinOfStepHeight]
  exact (rnaStep_eq_iff G.2 i).2.1

/-- Step `i` of `rnaToPeaklessMotzkinEquiv l G` is `.level` iff `i` is isolated from `h`-bonds. -/
theorem rnaToPeaklessMotzkinEquiv_step_eq_level_iff {l : ℕ} (G : RNASecondaryStructure l)
    (i : Fin l) :
    (rnaToPeaklessMotzkinEquiv l G).1.step i = .level ↔ ∀ j : Fin l, ¬ IsHBond G.1 i j := by
  change (rnaToPath G).1.step i = .level ↔ _
  rw [rnaToPath, step_motzkinOfStepHeight]
  exact (rnaStep_eq_iff G.2 i).2.2

/-! ### Concrete size-`10` secondary structure and peakless Motzkin diagram -/

private def fig1Graph : SimpleGraph (Fin 10) where
  Adj a b :=
    IsPBond a b ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨ (a = 5 ∧ b = 9) ∨ (a = 9 ∧ b = 5) ∨
      (a = 6 ∧ b = 8) ∨ (a = 8 ∧ b = 6)
  symm := ⟨fun _ _ h ↦ by
    rcases h with hp | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hp.symm
    all_goals simp⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with hp | h1 | h2 | h3 | h4 | h5 | h6
    · exact hp.ne rfl
    all_goals omega⟩

private theorem isHBond_fig1Graph_iff (a b : Fin 10) :
    IsHBond fig1Graph a b ↔
      (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨ (a = 5 ∧ b = 9) ∨ (a = 9 ∧ b = 5) ∨
        (a = 6 ∧ b = 8) ∨ (a = 8 ∧ b = 6) := by
  rw [isHBond_iff]
  refine ⟨fun ⟨hadj, hd⟩ ↦ ?_, fun h ↦ ⟨Or.inr h, ?_⟩⟩
  · rcases hadj with hp | h
    · rw [isPBond_iff] at hp; omega
    · exact h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      decide

/-- The concrete RNA secondary structure on `10` bases with `0`-indexed `h`-bonds `{1, 3}`,
`{5, 9}`, and `{6, 8}` (`1`-indexed `2/4`, `6/10`, `7/9`). -/
def fig1SecondaryStructure : RNASecondaryStructure 10 :=
  ⟨fig1Graph, by
    refine (isRNASecondaryStructure_iff fig1Graph).mpr ⟨fun _ _ hp ↦ Or.inl hp, ?_, ?_⟩
    · intro a b₁ b₂ h₁ h₂
      rw [isHBond_fig1Graph_iff] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h₂ with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ |
          ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        first | rfl | cases h1
    · intro a b c d hab hcd hac hcb
      rw [isHBond_fig1Graph_iff] at hab hcd
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ <;>
        rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ <;>
        omega⟩

/-- Adjacency characterization of `fig1SecondaryStructure`. -/
theorem fig1SecondaryStructure_adj_iff (a b : Fin 10) :
    fig1SecondaryStructure.1.Adj a b ↔
      IsPBond a b ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨ (a = 5 ∧ b = 9) ∨ (a = 9 ∧ b = 5) ∨
        (a = 6 ∧ b = 8) ∨ (a = 8 ∧ b = 6) := by
  rfl

/-- Decidability of adjacency in `fig1SecondaryStructure`. -/
scoped instance instDecidableRelFig1SecondaryStructure :
    DecidableRel fig1SecondaryStructure.1.Adj :=
  fun a b ↦ decidable_of_iff _ (fig1SecondaryStructure_adj_iff a b).symm

/-- Concrete refutation on `fig1SecondaryStructure` of strict `a < d ∧ d < b` across all edges
(using `h`-bond `{1, 3}` and backbone `p`-bond `{2, 3}`). -/
theorem not_strict_adj_noncrossing_fig1SecondaryStructure :
    ¬ (∀ a b c d : Fin 10,
      fig1SecondaryStructure.1.Adj a b → fig1SecondaryStructure.1.Adj c d →
        a < c → c < b → a < d ∧ d < b) :=
  not_strict_adj_noncrossing_of_exists_isHBond (fun _ _ hp ↦ Or.inl hp)
    ⟨1, 3, (isHBond_fig1Graph_iff 1 3).mpr (Or.inl ⟨rfl, rfl⟩)⟩

/-- The peakless Motzkin path associated to `fig1SecondaryStructure` has step sequence
`[.level, .up, .level, .down, .level, .up, .up, .level, .down, .down]`. -/
theorem rnaToPeaklessMotzkinEquiv_fig1_steps :
    List.ofFn (rnaToPeaklessMotzkinEquiv 10 fig1SecondaryStructure).1.step =
      [.level, .up, .level, .down, .level, .up, .up, .level, .down, .down] := by
  have h0 : (rnaToPeaklessMotzkinEquiv 10 fig1SecondaryStructure).1.step 0 = .level :=
    (rnaToPeaklessMotzkinEquiv_step_eq_level_iff _ 0).mpr (by decide)
  have h1 : (rnaToPeaklessMotzkinEquiv 10 fig1SecondaryStructure).1.step 1 = .up :=
    (rnaToPeaklessMotzkinEquiv_step_eq_up_iff _ 1).mpr ⟨3, by decide⟩
  have h2 : (rnaToPeaklessMotzkinEquiv 10 fig1SecondaryStructure).1.step 2 = .level :=
    (rnaToPeaklessMotzkinEquiv_step_eq_level_iff _ 2).mpr (by decide)
  have h3 : (rnaToPeaklessMotzkinEquiv 10 fig1SecondaryStructure).1.step 3 = .down :=
    (rnaToPeaklessMotzkinEquiv_step_eq_down_iff _ 3).mpr ⟨1, by decide⟩
  have h4 : (rnaToPeaklessMotzkinEquiv 10 fig1SecondaryStructure).1.step 4 = .level :=
    (rnaToPeaklessMotzkinEquiv_step_eq_level_iff _ 4).mpr (by decide)
  have h5 : (rnaToPeaklessMotzkinEquiv 10 fig1SecondaryStructure).1.step 5 = .up :=
    (rnaToPeaklessMotzkinEquiv_step_eq_up_iff _ 5).mpr ⟨9, by decide⟩
  have h6 : (rnaToPeaklessMotzkinEquiv 10 fig1SecondaryStructure).1.step 6 = .up :=
    (rnaToPeaklessMotzkinEquiv_step_eq_up_iff _ 6).mpr ⟨8, by decide⟩
  have h7 : (rnaToPeaklessMotzkinEquiv 10 fig1SecondaryStructure).1.step 7 = .level :=
    (rnaToPeaklessMotzkinEquiv_step_eq_level_iff _ 7).mpr (by decide)
  have h8 : (rnaToPeaklessMotzkinEquiv 10 fig1SecondaryStructure).1.step 8 = .down :=
    (rnaToPeaklessMotzkinEquiv_step_eq_down_iff _ 8).mpr ⟨6, by decide⟩
  have h9 : (rnaToPeaklessMotzkinEquiv 10 fig1SecondaryStructure).1.step 9 = .down :=
    (rnaToPeaklessMotzkinEquiv_step_eq_down_iff _ 9).mpr ⟨5, by decide⟩
  simp [List.ofFn_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- The peakless Motzkin path associated to `fig1SecondaryStructure` has height sequence
`[0, 0, 1, 1, 0, 0, 1, 2, 2, 1, 0]`. -/
theorem rnaToPeaklessMotzkinEquiv_fig1_heights :
    List.ofFn (rnaToPeaklessMotzkinEquiv 10 fig1SecondaryStructure).1.height =
      [0, 0, 1, 1, 0, 0, 1, 2, 2, 1, 0] := by
  let ω := (rnaToPeaklessMotzkinEquiv 10 fig1SecondaryStructure).1
  have hsteps := rnaToPeaklessMotzkinEquiv_fig1_steps
  have hs : ∀ i : Fin 10, ω.step i =
      ([.level, .up, .level, .down, .level, .up, .up, .level, .down, .down] :
        List Combinatorics.MotzkinStep)[i.1] := fun i ↦ by
    have h := congrArg (fun L ↦ L[i.1]?) hsteps
    simp only [List.getElem?_ofFn, i.2, ↓reduceDIte, Fin.eta] at h
    rcases i with ⟨n, hi⟩
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    all_goals first | exact Option.some.inj h | omega
  have h0 : ω.height 0 = 0 := ω.height_zero
  have h1 : ω.height 1 = 0 := by
    have h := (step_height_eq ω 0).2.1 (hs 0); change ω.height 1 = ω.height 0 at h; omega
  have h2 : ω.height 2 = 1 := by
    have h := (step_height_eq ω 1).1 (hs 1); change ω.height 2 = ω.height 1 + 1 at h; omega
  have h3 : ω.height 3 = 1 := by
    have h := (step_height_eq ω 2).2.1 (hs 2); change ω.height 3 = ω.height 2 at h; omega
  have h4 : ω.height 4 = 0 := by
    have h := (step_height_eq ω 3).2.2 (hs 3); change ω.height 3 = ω.height 4 + 1 at h; omega
  have h5 : ω.height 5 = 0 := by
    have h := (step_height_eq ω 4).2.1 (hs 4); change ω.height 5 = ω.height 4 at h; omega
  have h6 : ω.height 6 = 1 := by
    have h := (step_height_eq ω 5).1 (hs 5); change ω.height 6 = ω.height 5 + 1 at h; omega
  have h7 : ω.height 7 = 2 := by
    have h := (step_height_eq ω 6).1 (hs 6); change ω.height 7 = ω.height 6 + 1 at h; omega
  have h8 : ω.height 8 = 2 := by
    have h := (step_height_eq ω 7).2.1 (hs 7); change ω.height 8 = ω.height 7 at h; omega
  have h9 : ω.height 9 = 1 := by
    have h := (step_height_eq ω 8).2.2 (hs 8); change ω.height 8 = ω.height 9 + 1 at h; omega
  have h10 : ω.height 10 = 0 := ω.height_last
  change List.ofFn ω.height = _
  simp [List.ofFn_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

end Papers.arxiv_2604_19898
