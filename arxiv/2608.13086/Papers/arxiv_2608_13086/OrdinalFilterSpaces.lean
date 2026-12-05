module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongqiang Yang, Nada Wu, "Axioms of
   Continuous Separation", arXiv:2608.13086, https://arxiv.org/abs/2608.13086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13086.Defs
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.Topology.Metrizable.Basic

import Papers.arxiv_2608_13086.Basic
import Papers.arxiv_2608_13086.CT2NotCT3
import Papers.arxiv_2608_13086.CT3NotCT4
import Papers.arxiv_2608_13086.FrechetAndCT1
import Mathlib.SetTheory.Cardinal.Cofinality.Basic
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Ordinal Filter Spaces $\alpha^+$ (§5b, L1105–1124)

This module formalizes the ordinal filter spaces $\alpha^+ = \alpha \cup \{\alpha\}$ from
Section 5b of Yang and Wu ("Axioms of Continuous Separation", `arXiv:2608.13086`), under
standard Lean axioms:

- **Carrier and basic API**: `OrdinalFilterSpace α`, with distinguished limit point `infty`
  ($\alpha$) and isolated points `ofOrd ξ` ($\xi < \alpha$), openness and closedness
  characterizations (`isOpen_iff`, `isClosed_iff`), `T1Space`, non-isolation of `infty` for limit
  ordinals (`not_isOpen_singleton_infty`), and discreteness otherwise
  (`discreteTopology_of_not_isSuccLimit`).
- **$CT_2$ property**: `ct2Space_ordinalFilterSpace` proves that $\alpha^+$ is always $CT_2$ for
  every infinite ordinal $\alpha$.
- **Metrizability and $CT_3$ equivalence**: `metrizableSpace_ordinalFilterSpace_iff`,
  `ct3Space_ordinalFilterSpace_iff_metrizableSpace`, and `ct3Space_ordinalFilterSpace_iff` prove
  that for every infinite ordinal $\alpha$, $\alpha^+$ is $CT_3$ iff it is metrizable iff
  $\mathrm{cf}(\alpha) \le \aleph_0$.
- **$CT_2$-not-$CT_3$ corollary**: `ordinalFilterSpace_ct2_not_ct3_of_aleph0_lt_cof` gives
  $CT_2$ spaces that are not $CT_3$ whenever $\aleph_0 < \mathrm{cf}(\alpha)$.

## Main declarations

- `Papers.arxiv_2608_13086.OrdinalFilterSpace`, `OrdinalFilterSpace.infty`,
  `OrdinalFilterSpace.ofOrd`, `OrdinalFilterSpace.isOpen_iff`, `OrdinalFilterSpace.isClosed_iff`.
- `Papers.arxiv_2608_13086.ct2Space_ordinalFilterSpace`,
  `Papers.arxiv_2608_13086.metrizableSpace_ordinalFilterSpace_iff`,
  `Papers.arxiv_2608_13086.ct3Space_ordinalFilterSpace_iff_metrizableSpace`,
  `Papers.arxiv_2608_13086.ct3Space_ordinalFilterSpace_iff`,
  `Papers.arxiv_2608_13086.ordinalFilterSpace_ct2_not_ct3_of_aleph0_lt_cof`.

## Source correspondence

- `Axioms-of-contiuous-separation_2.tex` (`arXiv:2608.13086`):
  - §5b (L1105–1124): `OrdinalFilterSpace`, `ct2Space_ordinalFilterSpace`,
    `metrizableSpace_ordinalFilterSpace_iff`, `ct3Space_ordinalFilterSpace_iff_metrizableSpace`,
    `ct3Space_ordinalFilterSpace_iff`, `ordinalFilterSpace_ct2_not_ct3_of_aleph0_lt_cof`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13086

open Cardinal Filter Function Ordinal Set TopologicalSpace Topology

/-! ### Definition and Basic Topology of $\alpha^+$ -/

section OrdinalFilterDef

/-- The ordinal filter space $\alpha^+ = \alpha \cup \{\alpha\}$, where every $\xi < \alpha$ is
isolated and open neighborhoods of $\alpha$ (`none`) contain a tail $(\xi_0, \alpha]$ for some
$\xi_0 < \alpha$. -/
structure OrdinalFilterSpace (α : Ordinal) where
  /-- Underlying optional ordinal below $\alpha$ (`none` represents $\alpha$). -/
  toOption : Option (Set.Iio α)

namespace OrdinalFilterSpace

/-- The distinguished point $\alpha$ of $\alpha^+$. -/
def infty {α : Ordinal} : OrdinalFilterSpace α := ⟨none⟩

/-- Embedding of an ordinal $\xi < \alpha$ into $\alpha^+$. -/
def ofOrd {α : Ordinal} (ξ : Set.Iio α) : OrdinalFilterSpace α := ⟨some ξ⟩

/-- Definitional unfolding of `OrdinalFilterSpace.infty`. -/
theorem infty_def {α : Ordinal} : (infty : OrdinalFilterSpace α) = ⟨none⟩ := by
  rfl

/-- Definitional unfolding of `OrdinalFilterSpace.ofOrd`. -/
theorem ofOrd_def {α : Ordinal} (ξ : Set.Iio α) : ofOrd ξ = ⟨some ξ⟩ := by
  rfl

/-- Extensionality for `OrdinalFilterSpace α`. -/
@[ext]
theorem ext {α : Ordinal} {x y : OrdinalFilterSpace α} (h : x.toOption = y.toOption) : x = y := by
  cases x; cases y; congr

@[simp]
theorem infty_ne_ofOrd {α : Ordinal} (ξ : Set.Iio α) :
    (infty : OrdinalFilterSpace α) ≠ ofOrd ξ := by
  intro h
  have h' := congrArg OrdinalFilterSpace.toOption h
  simp [infty, ofOrd] at h'

@[simp]
theorem ofOrd_ne_infty {α : Ordinal} (ξ : Set.Iio α) :
    ofOrd ξ ≠ (infty : OrdinalFilterSpace α) := by
  intro h
  have h' := congrArg OrdinalFilterSpace.toOption h
  simp [infty, ofOrd] at h'

@[simp]
theorem ofOrd_inj {α : Ordinal} {ξ η : Set.Iio α} : ofOrd ξ = ofOrd η ↔ ξ = η := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h' := congrArg OrdinalFilterSpace.toOption h
  simpa [ofOrd] using h'

/-- Every point of $\alpha^+$ is either `infty` or `ofOrd ξ` for some $\xi < \alpha$. -/
theorem eq_infty_or_exists_ofOrd {α : Ordinal} (x : OrdinalFilterSpace α) :
    x = infty ∨ ∃ ξ : Set.Iio α, x = ofOrd ξ := by
  rcases x with ⟨_ | ξ⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨ξ, rfl⟩

/-- The topology on $\alpha^+$: a subset $U$ is open iff whenever `infty ∈ U` and $\alpha > 0$,
there exists $\xi_0 < \alpha$ such that `ofOrd ξ ∈ U` for all $\xi_0 < \xi < \alpha$. -/
instance instTopologicalSpace (α : Ordinal) : TopologicalSpace (OrdinalFilterSpace α) where
  IsOpen U := infty ∈ U → Nonempty (Set.Iio α) →
    ∃ ξ₀ : Set.Iio α, ∀ ξ : Set.Iio α, ξ₀ < ξ → ofOrd ξ ∈ U
  isOpen_univ _ hne := ⟨hne.some, fun _ _ ↦ trivial⟩
  isOpen_inter U V hU hV hUV hne := by
    obtain ⟨ξ₁, hξ₁⟩ := hU hUV.1 hne
    obtain ⟨ξ₂, hξ₂⟩ := hV hUV.2 hne
    exact ⟨max ξ₁ ξ₂, fun ξ hξ ↦
      ⟨hξ₁ ξ ((le_max_left ξ₁ ξ₂).trans_lt hξ), hξ₂ ξ ((le_max_right ξ₁ ξ₂).trans_lt hξ)⟩⟩
  isOpen_sUnion S hS hmem hne := by
    obtain ⟨U, hUS, hUmem⟩ := hmem
    obtain ⟨ξ₀, hξ₀⟩ := hS U hUS hUmem hne
    exact ⟨ξ₀, fun ξ hξ ↦ ⟨U, hUS, hξ₀ ξ hξ⟩⟩

/-- Openness characterization in `OrdinalFilterSpace α`. -/
theorem isOpen_iff {α : Ordinal} {U : Set (OrdinalFilterSpace α)} :
    IsOpen U ↔ (infty ∈ U → Nonempty (Set.Iio α) →
      ∃ ξ₀ : Set.Iio α, ∀ ξ : Set.Iio α, ξ₀ < ξ → ofOrd ξ ∈ U) :=
  Iff.rfl

/-- Every point `ofOrd ξ` ($\xi < \alpha$) is isolated in $\alpha^+$. -/
theorem isOpen_singleton_ofOrd {α : Ordinal} (ξ : Set.Iio α) :
    IsOpen ({ofOrd ξ} : Set (OrdinalFilterSpace α)) :=
  fun h ↦ absurd h (infty_ne_ofOrd ξ)

/-- Closedness characterization in `OrdinalFilterSpace α` for $\alpha > 0$: $A$ is closed iff
`infty ∈ A` or $\{\xi < \alpha \mid \mathrm{ofOrd}\ \xi \in A\}$ is bounded above in $\alpha$. -/
theorem isClosed_iff {α : Ordinal} [hne : Nonempty (Set.Iio α)]
    {A : Set (OrdinalFilterSpace α)} :
    IsClosed A ↔ infty ∈ A ∨ BddAbove {ξ : Set.Iio α | ofOrd ξ ∈ A} := by
  rw [← isOpen_compl_iff, isOpen_iff]
  refine ⟨fun h ↦ ?_, fun h hnot _ ↦ ?_⟩
  · by_cases hinf : infty ∈ A
    · exact Or.inl hinf
    · obtain ⟨ξ₀, hξ₀⟩ := h hinf hne
      exact Or.inr ⟨ξ₀, fun ξ hξ ↦ not_lt.mp fun hlt ↦ hξ₀ ξ hlt hξ⟩
  · rcases h with hinf | ⟨ξ₀, hξ₀⟩
    · exact absurd hinf hnot
    · exact ⟨ξ₀, fun ξ hξ hmem ↦ not_lt_of_ge (hξ₀ hmem) hξ⟩

instance instT1Space (α : Ordinal) : T1Space (OrdinalFilterSpace α) where
  t1 x := by
    rw [← isOpen_compl_iff, isOpen_iff]
    intro hinf _
    rcases eq_infty_or_exists_ofOrd x with rfl | ⟨ξ, rfl⟩
    · exact absurd (Set.mem_singleton infty) hinf
    · exact ⟨ξ, fun η hη hmem ↦ hη.ne' (ofOrd_inj.mp (Set.mem_singleton_iff.mp hmem))⟩

/-- When $\alpha$ is a limit ordinal, `infty` is not isolated in $\alpha^+$. -/
theorem not_isOpen_singleton_infty {α : Ordinal} (hlim : Order.IsSuccLimit α) :
    ¬ IsOpen ({infty} : Set (OrdinalFilterSpace α)) := by
  intro hopen
  obtain ⟨ξ₀, hξ₀⟩ := isOpen_iff.mp hopen (Set.mem_singleton infty) ⟨⟨0, hlim.pos⟩⟩
  let ξ₁ : Set.Iio α := ⟨ξ₀.1 + 1, hlim.add_one_lt ξ₀.2⟩
  exact ofOrd_ne_infty ξ₁ (Set.mem_singleton_iff.mp (hξ₀ ξ₁ (lt_add_one ξ₀.1)))

/-- When $\alpha$ is not a limit ordinal, $\alpha^+$ is discrete. -/
theorem discreteTopology_of_not_isSuccLimit {α : Ordinal} (hnlim : ¬ Order.IsSuccLimit α) :
    DiscreteTopology (OrdinalFilterSpace α) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  rcases eq_infty_or_exists_ofOrd x with rfl | ⟨ξ, rfl⟩
  · rw [isOpen_iff]
    intro _ hne
    rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hlim
    · exact absurd (Set.mem_Iio.mp hne.some.2) (not_lt_of_ge zero_le)
    · refine ⟨⟨β, Order.lt_succ β⟩, fun ξ hξ ↦ ?_⟩
      have hle : ξ.1 ≤ β := Order.lt_succ_iff.mp (ξ.2 : ξ.1 < Order.succ β)
      exact absurd hξ (not_lt_of_ge hle)
    · exact absurd hlim hnlim
  · exact isOpen_singleton_ofOrd ξ

end OrdinalFilterSpace

end OrdinalFilterDef

/-! ### Separation, Metrizability, and $CT_3$ Characterization of $\alpha^+$ -/

section OrdinalFilterSeparation

universe u

private lemma cof_le_aleph0_of_cofinal_nat {α : Ordinal.{u}} (s : ℕ → Set.Iio α)
    (hs : IsCofinal (Set.range s)) : α.cof ≤ ℵ₀ := by
  have hle : Order.cof (Set.Iio α) ≤ #(Set.range s) := Order.cof_le hs
  have hrng : #(Set.range s) ≤ (ℵ₀ : Cardinal) := by simpa using Cardinal.mk_range_le_lift (f := s)
  exact Cardinal.lift_le.mp <| by simpa [Ordinal.cof_Iio] using hle.trans hrng

private lemma isOpen_tail_ofOrd {α : Ordinal.{u}} (η : Set.Iio α) :
    IsOpen ({x : OrdinalFilterSpace α |
      x = OrdinalFilterSpace.infty ∨ ∃ ζ : Set.Iio α, η < ζ ∧ x = OrdinalFilterSpace.ofOrd ζ}) :=
  fun _ _ ↦ ⟨η, fun ζ hζ ↦ Or.inr ⟨ζ, hζ, rfl⟩⟩

private lemma exists_strictMono_cofinal_of_cof_le {α : Ordinal.{u}} (hlim : Order.IsSuccLimit α)
    (hcof : α.cof ≤ ℵ₀) :
    ∃ r : ℕ → Set.Iio α, StrictMono r ∧ (∀ ξ : Set.Iio α, ∃ n : ℕ, ξ < r n) ∧
      ∃ ζ : Set.Iio α, ζ < r 0 := by
  have hne : Nonempty (Set.Iio α) := ⟨⟨0, hlim.pos⟩⟩
  have hcof_Iio : Order.cof (Set.Iio α) ≤ (ℵ₀ : Cardinal) := by
    rw [Ordinal.cof_Iio, ← Ordinal.lift_cof]
    simpa using Cardinal.lift_le.{u + 1, u}.mpr hcof
  obtain ⟨S, hS_cof, hS_card⟩ := Order.exists_cof_eq (Set.Iio α)
  have _ : Countable S := Cardinal.mk_le_aleph0_iff.mp (hS_card.trans_le hcof_Iio)
  obtain ⟨ξ₀, hξ₀S, _⟩ := hS_cof hne.some
  have _ : Nonempty S := ⟨⟨ξ₀, hξ₀S⟩⟩
  obtain ⟨e, he_surj⟩ := exists_surjective_nat S
  let s : ℕ → Set.Iio α := fun n ↦ (e n).1
  let r : ℕ → Set.Iio α := Nat.rec ⟨(s 0).1 + 1, hlim.add_one_lt (s 0).2⟩ fun n cur ↦
    ⟨(max cur (s (n + 1))).1 + 1, hlim.add_one_lt (max cur (s (n + 1))).2⟩
  have hr_succ : ∀ n, r n < r (n + 1) := fun n ↦
    (le_max_left (r n) (s (n + 1))).trans_lt (lt_add_one (max (r n) (s (n + 1))).1)
  have hs_le : ∀ n, s n < r n := fun n ↦ by
    cases n with
    | zero => exact lt_add_one (s 0).1
    | succ k =>
      exact (le_max_right (r k) (s (k + 1))).trans_lt (lt_add_one (max (r k) (s (k + 1))).1)
  refine ⟨r, strictMono_nat_of_lt_succ hr_succ, fun ξ ↦ ?_, s 0, hs_le 0⟩
  obtain ⟨η, hηS, hη_ge⟩ := hS_cof ξ
  obtain ⟨n, hn⟩ := he_surj ⟨η, hηS⟩
  have hsn : s n = η := congrArg (fun x : S ↦ (x : Set.Iio α)) hn
  exact ⟨n, hη_ge.trans_lt (hsn ▸ hs_le n)⟩

/-- For every infinite ordinal $\alpha$, the ordinal filter space $\alpha^+$ is $CT_2$. -/
theorem ct2Space_ordinalFilterSpace (α : Ordinal.{u}) (hα : ω ≤ α) :
    CT2Space (OrdinalFilterSpace α) := by
  let D : Set (OrdinalFilterSpace α) := Set.range OrdinalFilterSpace.ofOrd
  have hXD : D ∪ {OrdinalFilterSpace.infty} = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true, D, Set.mem_range]
    rcases OrdinalFilterSpace.eq_infty_or_exists_ofOrd x with rfl | ⟨ξ, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl ⟨ξ, rfl⟩
  have hD_disc : DiscreteTopology D := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨_, ⟨ξ, rfl⟩⟩
    have himg : ({⟨OrdinalFilterSpace.ofOrd ξ, ⟨ξ, rfl⟩⟩} : Set D) =
        Subtype.val ⁻¹' {OrdinalFilterSpace.ofOrd ξ} := by ext y; simp [Subtype.ext_iff]
    exact himg ▸ (OrdinalFilterSpace.isOpen_singleton_ofOrd ξ).preimage continuous_subtype_val
  let toOrd : D → Set.Iio α := fun d ↦ d.2.choose
  have htoOrd_spec : ∀ d : D, OrdinalFilterSpace.ofOrd (toOrd d) = d.1 := fun d ↦ d.2.choose_spec
  have htoOrd_inj : Function.Injective toOrd := fun d₁ d₂ h ↦ Subtype.ext
    ((htoOrd_spec d₁).symm.trans ((congrArg OrdinalFilterSpace.ofOrd h).trans (htoOrd_spec d₂)))
  let _ : Nonempty (Set.Iio α) := ⟨⟨0, Ordinal.omega0_pos.trans_le hα⟩⟩
  refine ct2Space_of_unique_nonIsolated_order OrdinalFilterSpace.infty D hXD
    ⟨LinearOrder.lift' toOrd htoOrd_inj, fun S ⟨b, hb⟩ ↦ ?_⟩
  rw [OrdinalFilterSpace.isClosed_iff]
  refine Or.inr ⟨toOrd b, fun ξ ⟨d, hdS, hd_eq⟩ ↦ ?_⟩
  have hle : toOrd d ≤ toOrd b := hb hdS
  rwa [OrdinalFilterSpace.ofOrd_inj.mp ((htoOrd_spec d).trans hd_eq)] at hle

private lemma metrizableSpace_ordinalFilterSpace_of_cof_le (α : Ordinal.{u})
    (hlim : Order.IsSuccLimit α) (hcof : α.cof ≤ ℵ₀) :
    MetrizableSpace (OrdinalFilterSpace α) := by
  classical
  have hne : Nonempty (Set.Iio α) := ⟨⟨0, hlim.pos⟩⟩
  obtain ⟨r, hr_mono, hr_cof, _⟩ := exists_strictMono_cofinal_of_cof_le hlim hcof
  let idx : Set.Iio α → ℕ := fun ξ ↦ Nat.find (hr_cof ξ)
  have hlt_idx : ∀ {N : ℕ} {η : Set.Iio α}, N < idx η ↔ r N ≤ η := fun {N η} ↦
    ⟨fun h ↦ not_lt.mp (Nat.find_min (hr_cof η) h), fun h ↦ lt_of_not_ge fun hle ↦
      not_lt_of_ge ((hr_mono.monotone hle).trans h) (Nat.find_spec (hr_cof η))⟩
  let w : OrdinalFilterSpace α → ℝ := fun x ↦ match x.toOption with
    | none => 0
    | some ξ => 1 / ((idx ξ : ℝ) + 1)
  have hw_nonneg : ∀ x, 0 ≤ w x := fun x ↦ by rcases x with ⟨_ | ξ⟩ <;> positivity
  have hw_pos : ∀ ξ : Set.Iio α, 0 < w (OrdinalFilterSpace.ofOrd ξ) := fun ξ ↦ by
    change 0 < 1 / ((idx ξ : ℝ) + 1); positivity
  let d : OrdinalFilterSpace α → OrdinalFilterSpace α → ℝ :=
    fun x y ↦ if x = y then 0 else max (w x) (w y)
  have hd_self : ∀ x, d x x = 0 := fun x ↦ by simp [d]
  have hd_comm : ∀ x y, d x y = d y x := fun x y ↦ by
    by_cases h : x = y <;> simp [d, h, Ne.symm, max_comm]
  have hd_nonneg : ∀ x y, 0 ≤ d x y := fun x y ↦ by
    dsimp only [d]; split_ifs
    · exact le_rfl
    · exact le_max_of_le_left (hw_nonneg x)
  have hd_tri : ∀ x y z, d x z ≤ d x y + d y z := fun x y z ↦ by
    by_cases hxz : x = z
    · subst hxz; simpa [hd_self] using add_nonneg (hd_nonneg x y) (hd_nonneg y x)
    · by_cases hxy : x = y
      · subst hxy; simp [hd_self]
      · by_cases hyz : y = z
        · subst hyz; simp [hd_self]
        · simp only [d, hxz, ↓reduceIte, max_le_iff]
          exact ⟨(by simp [d, hxy] : w x ≤ d x y).trans (le_add_of_nonneg_right (hd_nonneg y z)),
            (by simp [d, hyz] : w z ≤ d y z).trans (le_add_of_nonneg_left (hd_nonneg x y))⟩
  have hd_eq0 : ∀ x y, d x y = 0 → x = y := fun x y h ↦ by
    by_contra hne_xy; simp only [d, hne_xy, ↓reduceIte] at h
    rcases OrdinalFilterSpace.eq_infty_or_exists_ofOrd x with rfl | ⟨ξ, rfl⟩
    · rcases OrdinalFilterSpace.eq_infty_or_exists_ofOrd y with rfl | ⟨η, rfl⟩
      · exact hne_xy rfl
      · linarith [hw_pos η, (le_max_right _ _).trans_eq h]
    · linarith [hw_pos ξ, (le_max_left _ _).trans_eq h]
  have hd_inf : ∀ η : Set.Iio α,
      d OrdinalFilterSpace.infty (OrdinalFilterSpace.ofOrd η) = 1 / ((idx η : ℝ) + 1) := by
    intro η
    have hnonneg : (0 : ℝ) ≤ 1 / ((idx η : ℝ) + 1) := by positivity
    dsimp only [d]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (OrdinalFilterSpace.infty_ne_ofOrd η)]
    dsimp only [w]
    rw [OrdinalFilterSpace.infty_def, OrdinalFilterSpace.ofOrd_def]
    exact max_eq_right hnonneg
  have hopen_eq : ∀ U : Set (OrdinalFilterSpace α),
      IsOpen U ↔ ∀ x ∈ U, ∃ ε > 0, ∀ y, d x y < ε → y ∈ U := fun U ↦ ⟨fun hU x hxU ↦ by
    rcases OrdinalFilterSpace.eq_infty_or_exists_ofOrd x with rfl | ⟨ξ, rfl⟩
    · obtain ⟨ξ₀, hξ₀⟩ := hU hxU hne
      refine ⟨1 / ((idx ξ₀ : ℝ) + 1), by positivity, fun y hy ↦ ?_⟩
      rcases OrdinalFilterSpace.eq_infty_or_exists_ofOrd y with rfl | ⟨η, rfl⟩
      · exact hxU
      · rw [hd_inf η, one_div_lt_one_div (by positivity) (by positivity)] at hy
        have hidx : idx ξ₀ < idx η := Nat.lt_of_add_lt_add_right (by exact_mod_cast hy)
        exact hξ₀ η ((Nat.find_spec (hr_cof ξ₀)).trans_le (hlt_idx.mp hidx))
    · refine ⟨w (OrdinalFilterSpace.ofOrd ξ), hw_pos ξ, fun y hy ↦ ?_⟩
      by_cases hyx : y = OrdinalFilterSpace.ofOrd ξ
      · rwa [hyx]
      · exfalso; have hle : w (OrdinalFilterSpace.ofOrd ξ) ≤ d (OrdinalFilterSpace.ofOrd ξ) y := by
          simp [d, Ne.symm hyx]
        linarith,
    fun h hxU _ ↦ by
    obtain ⟨ε, hε, hball⟩ := h OrdinalFilterSpace.infty hxU
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨r N, fun η hη ↦ hball (OrdinalFilterSpace.ofOrd η) ?_⟩
    have hdiv : 1 / ((idx η : ℝ) + 1) < 1 / ((N : ℝ) + 1) := by
      rw [one_div_lt_one_div (by positivity) (by positivity)]
      exact_mod_cast Nat.add_lt_add_right (hlt_idx.mpr hη.le) 1
    exact (hd_inf η).symm ▸ hdiv.trans hN⟩
  exact @EMetricSpace.metrizableSpace _
    (MetricSpace.ofDistTopology d hd_self hd_comm hd_tri hopen_eq hd_eq0).toEMetricSpace

/-- Characterization of metrizability of $\alpha^+$ (part of §5b, L1116–1117): for every
infinite ordinal $\alpha$, $\alpha^+$ is metrizable iff $\mathrm{cf}(\alpha) \le \aleph_0$. -/
theorem metrizableSpace_ordinalFilterSpace_iff (α : Ordinal.{u}) (hα : ω ≤ α) :
    MetrizableSpace (OrdinalFilterSpace α) ↔ α.cof ≤ ℵ₀ := by
  constructor
  · intro _
    by_cases hlim : Order.IsSuccLimit α
    · have : FirstCountableTopology (OrdinalFilterSpace α) := inferInstance
      obtain ⟨U, _, hU_basis⟩ :=
        (𝓝 (OrdinalFilterSpace.infty : OrdinalFilterSpace α)).exists_antitone_seq
      have hex : ∀ n : ℕ, ∃ ξ : Set.Iio α, ∀ η : Set.Iio α, ξ < η →
          OrdinalFilterSpace.ofOrd η ∈ U n := fun n ↦ by
        obtain ⟨V, hVU, hVopen, hVinf⟩ := mem_nhds_iff.mp (hU_basis.mpr ⟨n, Subset.rfl⟩)
        obtain ⟨ξ, hξ⟩ := OrdinalFilterSpace.isOpen_iff.mp hVopen hVinf ⟨⟨0, hlim.pos⟩⟩
        exact ⟨ξ, fun η hη ↦ hVU (hξ η hη)⟩
      choose ξ hξ using hex
      refine cof_le_aleph0_of_cofinal_nat ξ fun η ↦ ?_
      obtain ⟨n, hn_sub⟩ := hU_basis.mp
        ((isOpen_tail_ofOrd η).mem_nhds (Or.inl rfl) : _ ∈ 𝓝 OrdinalFilterSpace.infty)
      refine ⟨ξ n, ⟨n, rfl⟩, not_lt.mp fun hlt ↦ ?_⟩
      rcases hn_sub (hξ n η hlt) with h_eq | ⟨ζ, hηζ, h_eq⟩
      · exact OrdinalFilterSpace.ofOrd_ne_infty η h_eq
      · exact hηζ.ne (OrdinalFilterSpace.ofOrd_inj.mp h_eq)
    · rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hlim'
      · exact absurd hα (not_le_of_gt Ordinal.omega0_pos)
      · rw [Order.succ_eq_add_one, Ordinal.cof_add_one]; exact Cardinal.one_le_aleph0
      · exact absurd hlim' hlim
  · intro hcof
    by_cases hlim : Order.IsSuccLimit α
    · exact metrizableSpace_ordinalFilterSpace_of_cof_le α hlim hcof
    · have : DiscreteTopology (OrdinalFilterSpace α) :=
        OrdinalFilterSpace.discreteTopology_of_not_isSuccLimit hlim
      exact inferInstance

private lemma ct3Space_ordinalFilterSpace_of_cof_le (α : Ordinal.{u}) (hlim : Order.IsSuccLimit α)
    (hcof : α.cof ≤ ℵ₀) : CT3Space (OrdinalFilterSpace α) := by
  classical
  let _ : Nonempty (Set.Iio α) := ⟨⟨0, hlim.pos⟩⟩
  rw [ct3Space_iff_pointClosed]; simp only [isCT3MapPoint_iff]
  obtain ⟨r, hr_mono, hr_cof, ζ₀, hζ₀⟩ := exists_strictMono_cofinal_of_cof_le hlim hcof
  let Bball : ℕ → Set (OrdinalFilterSpace α)
    | 0 => Set.univ
    | n + 1 => {x | x = OrdinalFilterSpace.infty ∨
        ∃ ξ : Set.Iio α, r n < ξ ∧ x = OrdinalFilterSpace.ofOrd ξ}
  have hB_clopen : ∀ k, IsClopen (Bball k) := fun k ↦ by
    cases k with
    | zero => exact isClopen_univ
    | succ n =>
      exact ⟨OrdinalFilterSpace.isClosed_iff.mpr (Or.inl (Or.inl rfl)), isOpen_tail_ofOrd (r n)⟩
  have hB_anti : Antitone Bball := antitone_nat_of_succ_le fun k x hx ↦ by
    cases k with
    | zero => exact Set.mem_univ _
    | succ m =>
      rcases hx with rfl | ⟨ξ, hξ, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨ξ, (hr_mono (Nat.lt_succ_self m)).trans hξ, rfl⟩
  have hinf_mem : ∀ k, OrdinalFilterSpace.infty ∈ Bball k := fun k ↦ by
    cases k <;> simp [Bball]
  have hx_iso : ∀ x : OrdinalFilterSpace α, x ≠ OrdinalFilterSpace.infty → IsOpen ({x} : Set _) :=
    fun x hx ↦ by
      rcases OrdinalFilterSpace.eq_infty_or_exists_ofOrd x with rfl | ⟨ξ, rfl⟩
      · exact absurd rfl hx
      · exact OrdinalFilterSpace.isOpen_singleton_ofOrd ξ
  have hζ₀_not : ∀ n, OrdinalFilterSpace.ofOrd ζ₀ ∉ Bball (n + 1) := by
    rintro n (h | ⟨ξ, hξ, heq⟩)
    · exact OrdinalFilterSpace.ofOrd_ne_infty _ h
    · exact not_lt_of_gt (hζ₀.trans_le (hr_mono.monotone (Nat.zero_le n)))
        (OrdinalFilterSpace.ofOrd_inj.mp heq ▸ hξ)
  let clBall (n : ℕ) : VietorisCloseds (OrdinalFilterSpace α) :=
    VietorisCloseds.ofNonemptyCloseds
      ⟨⟨Bball (n + 1), (hB_clopen (n + 1)).isClosed⟩, ⟨OrdinalFilterSpace.infty, hinf_mem (n + 1)⟩⟩
  let clBallCompl (n : ℕ) : VietorisCloseds (OrdinalFilterSpace α) :=
    VietorisCloseds.ofNonemptyCloseds
      ⟨⟨(Bball (n + 1))ᶜ, (hB_clopen (n + 1)).isOpen.isClosed_compl⟩,
        ⟨OrdinalFilterSpace.ofOrd ζ₀, hζ₀_not n⟩⟩
  let T3d : Set (pointClosed (OrdinalFilterSpace α)) :=
    {p | ∃ n : ℕ, (∃ b₀ ∈ (p.1.2 : Set _), b₀ ∈ Bball n) ∧ p.1.1 ∉ Bball n}
  let T3u (n : ℕ) : Set (pointClosed (OrdinalFilterSpace α)) :=
    {p | p.1.1 ∈ Bball n ∧ p.1.1 ∉ Bball (n + 1) ∧ Disjoint (p.1.2 : Set _) (Bball (n + 1)) ∧
      (∃ b₀ ∈ (p.1.2 : Set _), b₀ ∈ Bball n)}
  let T3uInf (n : ℕ) : Set (pointClosed (OrdinalFilterSpace α)) :=
    {p | p.1.1 ∈ Bball (n + 1) ∧ Disjoint (p.1.2 : Set _) (Bball (n + 1)) ∧
      (∃ b₀ ∈ (p.1.2 : Set _), b₀ ∈ Bball n)}
  have huniq : ∀ B : Set (OrdinalFilterSpace α), ∀ m n,
      Disjoint B (Bball (m + 1)) → (∃ b₀ ∈ B, b₀ ∈ Bball m) →
      Disjoint B (Bball (n + 1)) → (∃ b₀ ∈ B, b₀ ∈ Bball n) → m = n := by
    intro B m n hm1 ⟨b₁, hb₁, hm2⟩ hn1 ⟨b₂, hb₂, hn2⟩
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Set.disjoint_left.mp hm1 hb₂ (hB_anti hlt hn2)
    · exact Set.disjoint_left.mp hn1 hb₁ (hB_anti hgt hm2)
  open NonemptyCloseds.VietorisSubspace in
  have hT3d_open : IsOpen T3d := by
    rw [isOpen_iff_forall_mem_open]; intro p ⟨n, ⟨b₀, hb₀, hbn⟩, hxn⟩
    refine ⟨Subtype.val ⁻¹' ({p.1.1} ×ˢ lowerOpen (Bball n)),
      fun q ⟨hq1, ⟨b, hb, hbn'⟩⟩ ↦ ⟨n, ⟨b, hb, hbn'⟩, (Set.mem_singleton_iff.mp hq1) ▸ hxn⟩,
      IsOpen.preimage continuous_subtype_val
        ((hx_iso p.1.1 fun h ↦ hxn (h ▸ hinf_mem n)).prod (isOpen_lowerOpen (hB_clopen n).isOpen)),
      ⟨Set.mem_singleton _, ⟨b₀, hb₀, hbn⟩⟩⟩
  open NonemptyCloseds.VietorisSubspace in
  have hT3u_open : ∀ n, IsOpen (T3u n) := fun n ↦ by
    rw [isOpen_iff_forall_mem_open]; intro p ⟨hxn, hxnp, hdisj, ⟨b₀, hb₀, hbn⟩⟩
    refine ⟨Subtype.val ⁻¹' ({p.1.1} ×ˢ (lowerOpen (Bball n) ∩ upperOpen (Bball (n + 1))ᶜ)),
      fun q ⟨hq1, ⟨b, hb, hbn'⟩, hqu⟩ ↦ ⟨(Set.mem_singleton_iff.mp hq1) ▸ hxn,
        (Set.mem_singleton_iff.mp hq1) ▸ hxnp, Set.subset_compl_iff_disjoint_right.mp hqu,
        ⟨b, hb, hbn'⟩⟩,
      IsOpen.preimage continuous_subtype_val
        ((hx_iso p.1.1 fun h ↦ hxnp (h ▸ hinf_mem (n + 1))).prod
          ((isOpen_lowerOpen (hB_clopen n).isOpen).inter
            (isOpen_upperOpen (hB_clopen (n + 1)).isClosed.isOpen_compl))),
      ⟨Set.mem_singleton _, ⟨b₀, hb₀, hbn⟩, Set.subset_compl_iff_disjoint_right.mpr hdisj⟩⟩
  open NonemptyCloseds.VietorisSubspace in
  have hT3uInf_open : ∀ n, IsOpen (T3uInf n) := fun n ↦ by
    have heq : T3uInf n = Subtype.val ⁻¹'
        (Bball (n + 1) ×ˢ (lowerOpen (Bball n) ∩ upperOpen (Bball (n + 1))ᶜ)) := by
      ext q; simp only [T3uInf, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod_eq,
        Set.mem_inter_iff, mem_lowerOpen_iff, mem_upperOpen_iff, Set.disjoint_iff_inter_eq_empty,
        Set.subset_compl_iff_disjoint_right]
      tauto
    exact heq ▸ IsOpen.preimage continuous_subtype_val ((hB_clopen (n + 1)).isOpen.prod
      ((isOpen_lowerOpen (hB_clopen n).isOpen).inter
        (isOpen_upperOpen (hB_clopen (n + 1)).isClosed.isOpen_compl)))
  have hcov : ∀ p : pointClosed (OrdinalFilterSpace α),
      p ∈ T3d ∨ (∃ n, p ∈ T3u n) ∨ (∃ n, p ∈ T3uInf n) := fun p ↦ by
    by_cases hex : ∃ k : ℕ, Disjoint (p.1.2 : Set _) (Bball k)
    · set k₀ := Nat.find hex
      have hk₀_ne0 : k₀ ≠ 0 := fun h0 ↦ by
        obtain ⟨b, hb⟩ := p.1.2.nonempty
        have hspec : Disjoint (p.1.2 : Set _) (Bball k₀) := Nat.find_spec hex
        rw [h0] at hspec
        exact Set.disjoint_left.mp hspec hb (Set.mem_univ b)
      let n : ℕ := k₀ - 1
      have hk_eq : k₀ = n + 1 := (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hk₀_ne0)).symm
      have hdisj : Disjoint (p.1.2 : Set _) (Bball (n + 1)) := by
        have hspec : Disjoint (p.1.2 : Set _) (Bball k₀) := Nat.find_spec hex
        rwa [hk_eq] at hspec
      have hmin : ∃ b₀ ∈ (p.1.2 : Set _), b₀ ∈ Bball n := by
        have hnot := Nat.find_min hex (show n < k₀ by omega)
        rwa [Set.not_disjoint_iff] at hnot
      by_cases hx1 : p.1.1 ∈ Bball n
      · by_cases hx2 : p.1.1 ∈ Bball (n + 1)
        · exact Or.inr (Or.inr ⟨n, hx2, hdisj, hmin⟩)
        · exact Or.inr (Or.inl ⟨n, hx1, hx2, hdisj, hmin⟩)
      · exact Or.inl ⟨n, hmin, hx1⟩
    · push Not at hex
      have hxne : p.1.1 ≠ OrdinalFilterSpace.infty := fun h ↦ by
        have hnot_mem : OrdinalFilterSpace.infty ∉ (p.1.2 : Set _) :=
          fun hmem ↦ (mem_pointClosed_iff.mp p.2) (by rwa [h])
        rcases OrdinalFilterSpace.isClosed_iff.mp p.1.2.isClosed with hinf | ⟨b, hb⟩
        · exact hnot_mem hinf
        · obtain ⟨m, hm⟩ := hr_cof b
          refine hex (m + 1) (Set.disjoint_left.mpr fun z hzB hzBall ↦ ?_)
          rcases hzBall with rfl | ⟨ξ, hξ, rfl⟩
          · exact hnot_mem hzB
          · exact not_lt_of_ge (hb hzB) (hm.trans hξ)
      rcases OrdinalFilterSpace.eq_infty_or_exists_ofOrd p.1.1 with h | ⟨ξ, hξ⟩
      · exact absurd h hxne
      · obtain ⟨m, hm⟩ := hr_cof ξ
        obtain ⟨b₀, hb₀, hbm⟩ := Set.not_disjoint_iff.mp (hex (m + 1))
        refine Or.inl ⟨m + 1, ⟨b₀, hb₀, hbm⟩, ?_⟩
        rw [hξ]; rintro (h_eq | ⟨ζ, hζ, heq⟩)
        · exact OrdinalFilterSpace.ofOrd_ne_infty _ h_eq
        · exact not_lt_of_gt hm (OrdinalFilterSpace.ofOrd_inj.mp heq ▸ hζ)
  have hdisj_uInf : ∀ p m n, p ∈ T3uInf m → p ∈ T3uInf n → m = n := fun p m n hm hn ↦
    huniq (p.1.2 : Set _) m n hm.2.1 hm.2.2 hn.2.1 hn.2.2
  have hdisj_d_uInf : ∀ p n, ¬ (p ∈ T3d ∧ p ∈ T3uInf n) := fun p n ⟨⟨m, ⟨b₀, hb₀, hbm⟩, hxm⟩, hn⟩ ↦
    have hmn : m ≤ n := not_lt.mp fun hgt ↦ Set.disjoint_left.mp hn.2.1 hb₀ (hB_anti hgt hbm)
    hxm (hB_anti (hmn.trans (Nat.le_succ n)) hn.1)
  have hdisj_u_uInf : ∀ p m n, ¬ (p ∈ T3u m ∧ p ∈ T3uInf n) := fun p m n ⟨hm, hn⟩ ↦ by
    have heq := huniq (p.1.2 : Set _) m n hm.2.2.1 hm.2.2.2 hn.2.1 hn.2.2
    subst heq; exact hm.2.1 hn.1
  have hxne_of_not_uInf : ∀ p : pointClosed (OrdinalFilterSpace α),
      ¬ (∃ n, p ∈ T3uInf n) → p.1.1 ≠ OrdinalFilterSpace.infty := fun p h hx ↦ by
    rcases hcov p with ⟨n, -, hxn⟩ | ⟨m, hm⟩ | hm
    · exact hxn (hx ▸ hinf_mem n)
    · exact hm.2.1 (hx ▸ hinf_mem (m + 1))
    · exact h hm
  let complementSingleton (p : pointClosed (OrdinalFilterSpace α))
      (hp : ¬ ∃ n, p ∈ T3uInf n) : VietorisCloseds (OrdinalFilterSpace α) :=
    VietorisCloseds.ofNonemptyCloseds
      ⟨⟨{p.1.1}ᶜ, (hx_iso p.1.1 (hxne_of_not_uInf p hp)).isClosed_compl⟩,
        ⟨p.1.2.nonempty.some, fun heq ↦
          (mem_pointClosed_iff.mp p.2) (heq ▸ p.1.2.nonempty.some_mem)⟩⟩
  have hclBall_coe : ∀ n, ((clBall n : VietorisCloseds _) : Set _) = Bball (n + 1) :=
    fun n ↦ VietorisCloseds.coe_ofNonemptyCloseds _
  have hclBallCompl_coe :
      ∀ n, ((clBallCompl n : VietorisCloseds _) : Set _) = (Bball (n + 1))ᶜ :=
    fun n ↦ VietorisCloseds.coe_ofNonemptyCloseds _
  have hcomp_coe :
      ∀ p hp, ((complementSingleton p hp : VietorisCloseds _) : Set _) = {p.1.1}ᶜ :=
    fun p hp ↦ VietorisCloseds.coe_ofNonemptyCloseds _
  let φ : pointClosed (OrdinalFilterSpace α) →
      VietorisCloseds (OrdinalFilterSpace α) × VietorisCloseds (OrdinalFilterSpace α) := fun p ↦
    if h : ∃ n : ℕ, p ∈ T3uInf n then (clBallCompl h.choose, clBall h.choose)
    else (complementSingleton p h, VietorisCloseds.singleton p.1.1)
  have hφ_neg : ∀ p (hp : ¬ ∃ n, p ∈ T3uInf n),
      φ p = (complementSingleton p hp, VietorisCloseds.singleton p.1.1) := fun p hp ↦ by
    dsimp only [φ]
    split_ifs
    rfl
  have hconst_iso : ∀ U : Set (pointClosed (OrdinalFilterSpace α)), IsOpen U →
      (∀ q ∈ U, ¬ ∃ m, q ∈ T3uInf m) → ∀ p ∈ U, ContinuousAt φ p := fun U hUo hnot p hp ↦ by
    refine (continuousAt_const (y := φ p)).congr_of_eventuallyEq ?_
    filter_upwards [(hUo.inter ((hx_iso p.1.1 (hxne_of_not_uInf p (hnot p hp))).preimage
      (continuous_fst.comp continuous_subtype_val))).mem_nhds ⟨hp, rfl⟩] with q ⟨hqU, hqx⟩
    change q.1.1 = p.1.1 at hqx
    rw [hφ_neg q (hnot q hqU), hφ_neg p (hnot p hp)]
    ext1 <;> apply SetLike.coe_injective
    · rw [hcomp_coe q (hnot q hqU), hcomp_coe p (hnot p hp), hqx]
    · simp only [VietorisCloseds.coe_singleton, hqx]
  refine ⟨φ, continuous_iff_continuousAt.mpr fun p ↦ ?_, fun p ↦ ?_⟩
  · rcases hcov p with hp | ⟨n, hp⟩ | ⟨n, hp⟩
    · exact hconst_iso T3d hT3d_open (fun q hq ⟨m, hm⟩ ↦ hdisj_d_uInf q m ⟨hq, hm⟩) p hp
    · exact hconst_iso (T3u n) (hT3u_open n)
        (fun q hq ⟨m, hm⟩ ↦ hdisj_u_uInf q n m ⟨hq, hm⟩) p hp
    · refine (continuousAt_const (y := (clBallCompl n, clBall n))).congr_of_eventuallyEq ?_
      filter_upwards [(hT3uInf_open n).mem_nhds hp] with q hq
      dsimp only [φ]
      split_ifs with hexq
      · rw [hdisj_uInf q hexq.choose n hexq.choose_spec hq]
      · exact absurd ⟨n, hq⟩ hexq
  · dsimp only [φ]
    split_ifs with h
    · have hspec := h.choose_spec
      refine ⟨?_, ?_, ?_⟩
      · rw [hclBallCompl_coe, hclBall_coe, Set.compl_union_self]
      · rw [← SetLike.mem_coe, hclBallCompl_coe]; exact not_not.mpr hspec.1
      · rw [hclBall_coe]; exact hspec.2.1
    · refine ⟨?_, ?_, ?_⟩
      · rw [hcomp_coe p h, VietorisCloseds.coe_singleton, Set.compl_union_self]
      · rw [← SetLike.mem_coe, hcomp_coe p h]; simp
      · rw [VietorisCloseds.coe_singleton, Set.disjoint_singleton_right]
        exact mem_pointClosed_iff.mp p.2

/-- Characterization of $CT_3$ vs metrizability for $\alpha^+$ (§5b, L1116–1117): for every
infinite ordinal $\alpha$, $\alpha^+$ is $CT_3$ iff it is metrizable. -/
theorem ct3Space_ordinalFilterSpace_iff_metrizableSpace (α : Ordinal.{u}) (hα : ω ≤ α) :
    CT3Space (OrdinalFilterSpace α) ↔ MetrizableSpace (OrdinalFilterSpace α) := by
  constructor
  · intro _
    by_cases hlim : Order.IsSuccLimit α
    · have hsfu : PaperLib.StrictlyFrechetUrysohnSpace (OrdinalFilterSpace α) :=
        ct3Space_to_strictlyFrechetUrysohnSpace _
      let Y : Set (OrdinalFilterSpace α) := Set.range OrdinalFilterSpace.ofOrd
      have hinf_cl : (OrdinalFilterSpace.infty : OrdinalFilterSpace α) ∈ closure Y := by
        rw [mem_closure_iff]; intro U hU hinfU
        obtain ⟨ξ₀, hξ₀⟩ := OrdinalFilterSpace.isOpen_iff.mp hU hinfU ⟨⟨0, hlim.pos⟩⟩
        let ξ₁ : Set.Iio α := ⟨ξ₀.1 + 1, hlim.add_one_lt ξ₀.2⟩
        exact ⟨OrdinalFilterSpace.ofOrd ξ₁, hξ₀ ξ₁ (lt_add_one ξ₀.1), ⟨ξ₁, rfl⟩⟩
      obtain ⟨u, hu_mem, hu_lim⟩ := PaperLib.frechetUrysohnAt_iff.mp
        ((PaperLib.strictlyFrechetUrysohnSpace_iff_forall_strictlyFrechetUrysohnAt.mp hsfu
          (OrdinalFilterSpace.infty : OrdinalFilterSpace α)).frechetUrysohnAt) Y hinf_cl
      let ξ : ℕ → Set.Iio α := fun n ↦ (hu_mem n).choose
      refine (metrizableSpace_ordinalFilterSpace_iff α hα).mpr
        (cof_le_aleph0_of_cofinal_nat ξ fun η ↦ ?_)
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (hu_lim ((isOpen_tail_ofOrd η).mem_nhds (Or.inl rfl)))
      have hn := hN N le_rfl
      rw [← (hu_mem N).choose_spec] at hn
      rcases hn with h_eq | ⟨ζ, hηζ, h_eq⟩
      · exact absurd h_eq (OrdinalFilterSpace.ofOrd_ne_infty _)
      · rw [← OrdinalFilterSpace.ofOrd_inj.mp h_eq] at hηζ
        exact ⟨ξ N, ⟨N, rfl⟩, hηζ.le⟩
    · have : DiscreteTopology (OrdinalFilterSpace α) :=
        OrdinalFilterSpace.discreteTopology_of_not_isSuccLimit hlim
      exact inferInstance
  · intro hmet
    by_cases hlim : Order.IsSuccLimit α
    · exact ct3Space_ordinalFilterSpace_of_cof_le α hlim
        ((metrizableSpace_ordinalFilterSpace_iff α hα).mp hmet)
    · have : DiscreteTopology (OrdinalFilterSpace α) :=
        OrdinalFilterSpace.discreteTopology_of_not_isSuccLimit hlim
      exact discrete_ct3Space

/-- Equivalence of $CT_3$ and countable cofinality for $\alpha^+$ (§5b, L1116–1117). -/
theorem ct3Space_ordinalFilterSpace_iff (α : Ordinal.{u}) (hα : ω ≤ α) :
    CT3Space (OrdinalFilterSpace α) ↔ α.cof ≤ ℵ₀ :=
  (ct3Space_ordinalFilterSpace_iff_metrizableSpace α hα).trans
    (metrizableSpace_ordinalFilterSpace_iff α hα)

/-- Corollary (L1123–1124): for any infinite ordinal $\alpha$ with uncountable cofinality,
$\alpha^+$ is $CT_2$ but not $CT_3$. -/
theorem ordinalFilterSpace_ct2_not_ct3_of_aleph0_lt_cof (α : Ordinal.{u}) (hα : ω ≤ α)
    (hcof : ℵ₀ < α.cof) :
    CT2Space (OrdinalFilterSpace α) ∧ ¬ CT3Space (OrdinalFilterSpace α) :=
  ⟨ct2Space_ordinalFilterSpace α hα,
    fun hct3 ↦ not_lt_of_ge ((ct3Space_ordinalFilterSpace_iff α hα).mp hct3) hcof⟩

end OrdinalFilterSeparation

end Papers.arxiv_2608_13086
