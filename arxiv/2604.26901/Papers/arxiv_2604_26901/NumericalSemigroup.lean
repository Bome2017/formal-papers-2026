module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Tringali, Kerou Wen, "On the
   automorphisms of the power semigroups of a numerical semigroup", arXiv:2604.26901,
   https://arxiv.org/abs/2604.26901, DOI: https://doi.org/10.1112/tlm3.70030. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Subgroup
public import TauCeti.NumberTheory.NumericalSemigroup.Basic

/-!
# Numerical Semigroups, Automorphism Rigidity, and Threshold Submonoids

This module develops the foundational theory of numerical semigroups (cofinite additive
subsemigroups of $\mathbb{N}$, not necessarily containing $0$) and numerical monoids (cofinite
additive submonoids of $\mathbb{N}$), establishing Frobenius-number characterizations in
$\mathbb{Z}$, triviality of $\mathrm{AddAut}(H)$ (Higgins 1969, Theorem 3), and the threshold
idempotent characterization of membership in $\mathcal{P}_0(H)$ for `arXiv:2604.26901`.

## Main declarations

- `Papers.arxiv_2604_26901.IsNumericalSemigroup`,
  `Papers.arxiv_2604_26901.adjoinZero`,
  `Papers.arxiv_2604_26901.numericalConductor`,
  `Papers.arxiv_2604_26901.numericalFrobenius`,
  `Papers.arxiv_2604_26901.isGreatest_compl_numericalFrobenius`,
  `Papers.arxiv_2604_26901.isGreatest_compl_numericalFrobenius_monoid`.
- `Papers.arxiv_2604_26901.twoThreeNumericalMonoid`,
  `Papers.arxiv_2604_26901.evenAndAtLeastFour`.
- `Papers.arxiv_2604_26901.isNumericalSemigroup_addAut_apply`,
  `Papers.arxiv_2604_26901.isNumericalSemigroup_subsingleton_addAut`,
  `Papers.arxiv_2604_26901.isNumericalSemigroup_monoid_addAut_apply`,
  `Papers.arxiv_2604_26901.isNumericalSemigroup_monoid_subsingleton_addAut`.
- `Papers.arxiv_2604_26901.tailSubmonoid`,
  `Papers.arxiv_2604_26901.puncturedTailSubmonoid`,
  `Papers.arxiv_2604_26901.mem_iff_tailSubmonoid_add_eq`.

## Source correspondence

- Source paper: `sect_01.tex` and
  `sect_03.tex` (`arXiv:2604.26901`)
  - `\label{sec:intro}` (`sect_01.tex:52-62, 120-122`): `IsNumericalSemigroup`, `adjoinZero`,
    `isNumericalSemigroup_adjoinZero_iff`, `isNumericalSemigroup_toAddSubsemigroup`,
    `numericalConductor`, `numericalFrobenius`, `isGreatest_compl_numericalFrobenius`,
    `isGreatest_compl_numericalFrobenius_monoid`, `twoThreeNumericalMonoid`,
    `evenAndAtLeastFour`.
  - `\label{(0,x) fixed}` (`sect_03.tex:18-22`, Higgins 1969, Theorem 3):
    `isNumericalSemigroup_addAut_apply`, `isNumericalSemigroup_subsingleton_addAut`,
    `isNumericalSemigroup_monoid_addAut_apply`, `isNumericalSemigroup_monoid_subsingleton_addAut`.
  - `\label{sec_01:eq(2)}` (`sect_03.tex:29-34`): `tailSubmonoid`, `puncturedTailSubmonoid`,
    `coe_puncturedTailSubmonoid`.
  - `\label{H_y+X=H_y*+X}` (`sect_03.tex:25-48`): `mem_iff_tailSubmonoid_add_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_26901

section NumericalSemigroupFoundations

/-- An additive subsemigroup of $\mathbb{N}$ is a numerical semigroup if its complement in
$\mathbb{N}$ is finite. -/
def IsNumericalSemigroup (H : AddSubsemigroup ℕ) : Prop := (H : Set ℕ)ᶜ.Finite

/-- Definitional unfolding of `IsNumericalSemigroup`. -/
lemma isNumericalSemigroup_def (H : AddSubsemigroup ℕ) :
    IsNumericalSemigroup H ↔ (H : Set ℕ)ᶜ.Finite := Iff.rfl

/-- Characterization of `IsNumericalSemigroup`. -/
@[simp, grind =] lemma isNumericalSemigroup_iff {H : AddSubsemigroup ℕ} :
    IsNumericalSemigroup H ↔ (H : Set ℕ)ᶜ.Finite := Iff.rfl

/-- Finite complement is equivalent to containing every sufficiently large natural number. -/
theorem isNumericalSemigroup_iff_exists_bound {H : AddSubsemigroup ℕ} :
    IsNumericalSemigroup H ↔ ∃ c : ℕ, ∀ n ≥ c, n ∈ H := by
  rw [isNumericalSemigroup_def, ← Filter.eventually_atTop, ← Nat.cofinite_eq_atTop,
    Filter.eventually_cofinite]
  simp only [Set.compl_def, SetLike.mem_coe]

/-- A numerical semigroup has a nonempty carrier. -/
theorem IsNumericalSemigroup.nonempty {H : AddSubsemigroup ℕ} (hH : IsNumericalSemigroup H) :
    (H : Set ℕ).Nonempty := by
  obtain ⟨c, hc⟩ := isNumericalSemigroup_iff_exists_bound.mp hH
  exact ⟨c, hc c le_rfl⟩

/-- The improper additive subsemigroup $\top = \mathbb{N}$ is a numerical semigroup. -/
theorem isNumericalSemigroup_top : IsNumericalSemigroup (⊤ : AddSubsemigroup ℕ) := by
  simp only [isNumericalSemigroup_iff, AddSubsemigroup.coe_top, Set.compl_univ, Set.finite_empty]

/-- Adjoining $0$ to $H \le \mathbb{N}$ yields an additive submonoid with carrier $\{0\} \cup H$. -/
def adjoinZero (H : AddSubsemigroup ℕ) : AddSubmonoid ℕ where
  carrier := insert 0 (H : Set ℕ)
  zero_mem' := Set.mem_insert 0 (H : Set ℕ)
  add_mem' := by
    rintro a b (rfl | ha) (rfl | hb)
    · exact Set.mem_insert 0 (H : Set ℕ)
    · exact Set.mem_insert_of_mem 0 (by simpa only [zero_add] using hb)
    · exact Set.mem_insert_of_mem 0 (by simpa only [add_zero] using ha)
    · exact Set.mem_insert_of_mem 0 (H.add_mem ha hb)

/-- Definitional unfolding of `adjoinZero`. -/
lemma adjoinZero_def (H : AddSubsemigroup ℕ) :
    (adjoinZero H : Set ℕ) = insert 0 (H : Set ℕ) := rfl

/-- The underlying set of `adjoinZero H` is `insert 0 H`. -/
@[simp, grind =] lemma coe_adjoinZero (H : AddSubsemigroup ℕ) :
    (adjoinZero H : Set ℕ) = insert 0 (H : Set ℕ) := rfl

/-- Membership in `adjoinZero H`. -/
@[simp, grind =] lemma mem_adjoinZero {H : AddSubsemigroup ℕ} {n : ℕ} :
    n ∈ adjoinZero H ↔ n = 0 ∨ n ∈ H := Set.mem_insert_iff

/-- Every element of $H$ belongs to `adjoinZero H`. -/
lemma subset_adjoinZero (H : AddSubsemigroup ℕ) : (H : Set ℕ) ⊆ (adjoinZero H : Set ℕ) :=
  Set.subset_insert 0 (H : Set ℕ)

/-- Adjoining $0$ to $H \le \mathbb{N}$ yields a numerical monoid iff $H$ is a numerical
semigroup. -/
theorem isNumericalSemigroup_adjoinZero_iff {H : AddSubsemigroup ℕ} :
    (adjoinZero H).IsNumericalSemigroup ↔ IsNumericalSemigroup H := by
  rw [AddSubmonoid.isNumericalSemigroup_def, isNumericalSemigroup_def, coe_adjoinZero]
  refine ⟨fun hfin ↦ (hfin.insert 0).subset fun x hx ↦ ?_,
    fun hfin ↦ hfin.subset (Set.compl_subset_compl.mpr (Set.subset_insert 0 (H : Set ℕ)))⟩
  by_cases hx0 : x = 0
  · exact Set.mem_insert_iff.mpr (Or.inl hx0)
  · exact Set.mem_insert_iff.mpr (Or.inr fun hmem ↦ (Set.mem_insert_iff.mp hmem).elim hx0 hx)

/-- The least $c \in \mathbb{N}$ such that every $n \ge c$ lies in $H$ (or $0$ if none exists). -/
noncomputable def numericalConductor (H : AddSubsemigroup ℕ) : ℕ := sInf {c : ℕ | ∀ n ≥ c, n ∈ H}

/-- Definitional unfolding of `numericalConductor`. -/
lemma numericalConductor_def (H : AddSubsemigroup ℕ) :
    numericalConductor H = sInf {c : ℕ | ∀ n ≥ c, n ∈ H} := rfl

/-- The integer Frobenius number `(numericalConductor H : ℤ) - 1` (equal to `-1` for `⊤`). -/
noncomputable def numericalFrobenius (H : AddSubsemigroup ℕ) : ℤ := (numericalConductor H : ℤ) - 1

/-- Definitional unfolding of `numericalFrobenius`. -/
lemma numericalFrobenius_def (H : AddSubsemigroup ℕ) :
    numericalFrobenius H = (numericalConductor H : ℤ) - 1 := rfl

/-- Adding $1$ to `numericalFrobenius H` recovers `numericalConductor H` in $\mathbb{Z}$. -/
theorem numericalFrobenius_add_one (H : AddSubsemigroup ℕ) :
    numericalFrobenius H + 1 = numericalConductor H := by rw [numericalFrobenius_def]; omega

/-- Every natural number at least `numericalConductor H` belongs to a numerical semigroup $H$. -/
theorem mem_of_numericalConductor_le {H : AddSubsemigroup ℕ} (hH : IsNumericalSemigroup H)
    {n : ℕ} (hn : numericalConductor H ≤ n) : n ∈ H :=
  Nat.sInf_mem (s := {c : ℕ | ∀ n ≥ c, n ∈ H})
    (isNumericalSemigroup_iff_exists_bound.mp hH) n hn

/-- For a numerical semigroup $H$, `numericalConductor H ≤ c` iff every $n \ge c$ lies in $H$. -/
theorem numericalConductor_le_iff {H : AddSubsemigroup ℕ} (hH : IsNumericalSemigroup H)
    {c : ℕ} : numericalConductor H ≤ c ↔ ∀ n ≥ c, n ∈ H :=
  ⟨fun hc _ hn ↦ mem_of_numericalConductor_le hH (hc.trans hn),
   fun hc ↦ Nat.sInf_le (s := {c : ℕ | ∀ n ≥ c, n ∈ H}) hc⟩

/-- Every natural number strictly above `numericalFrobenius H` belongs to $H$. -/
theorem mem_of_numericalFrobenius_lt {H : AddSubsemigroup ℕ} (hH : IsNumericalSemigroup H)
    {n : ℕ} (hn : numericalFrobenius H < n) : n ∈ H := by
  apply mem_of_numericalConductor_le hH; rw [numericalFrobenius_def] at hn; omega

/-- A natural number $n$ equals `numericalFrobenius H` iff $n \notin H$ and every $k > n$ lies in
$H$. -/
theorem numericalFrobenius_eq_natCast_iff (H : AddSubsemigroup ℕ) (n : ℕ) :
    numericalFrobenius H = n ↔ n ∉ H ∧ ∀ k > n, k ∈ H := by
  have hcast : numericalFrobenius H = n ↔ numericalConductor H = n + 1 := by
    rw [numericalFrobenius_def]; omega
  rw [hcast, numericalConductor_def,
    Nat.sInf_upward_closed_eq_succ_iff (s := {c : ℕ | ∀ n ≥ c, n ∈ H})
      (fun _ _ hle hc k hk ↦ hc k (hle.trans hk)) n]
  refine ⟨fun ⟨htail, hnot⟩ ↦ ⟨fun hn ↦ hnot fun k hk ↦ ?_, fun k hk ↦ htail k (by omega)⟩,
    fun ⟨hnot, htail⟩ ↦ ⟨fun k hk ↦ htail k (by omega), fun hc ↦ hnot (hc n le_rfl)⟩⟩
  rcases hk.eq_or_lt with rfl | hklt
  · exact hn
  · exact htail k (by omega)

/-- For any numerical semigroup $H \le \mathbb{N}$, `numericalFrobenius H` is the greatest element
of $\mathbb{Z} \setminus H$. -/
theorem isGreatest_compl_numericalFrobenius {H : AddSubsemigroup ℕ}
    (hH : IsNumericalSemigroup H) :
    IsGreatest ((Nat.cast '' (H : Set ℕ))ᶜ : Set ℤ) (numericalFrobenius H) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨m, hm, hmeq⟩
    have hcond : numericalConductor H ≤ m := (numericalConductor_le_iff hH).mpr fun n hn ↦ by
      rcases hn.eq_or_lt with rfl | hlt
      · exact hm
      · exact mem_of_numericalConductor_le hH (by rw [numericalFrobenius_def] at hmeq; omega)
    rw [numericalFrobenius_def] at hmeq; omega
  · intro z hz
    by_contra! hlt
    have hz0 : 0 ≤ z := by rw [numericalFrobenius_def] at hlt; omega
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
    exact hz ⟨n, mem_of_numericalFrobenius_lt hH hlt, rfl⟩

/-- An additive submonoid $M \le \mathbb{N}$ is a numerical monoid iff `M.toAddSubsemigroup` is a
numerical semigroup. -/
theorem isNumericalSemigroup_toAddSubsemigroup (M : AddSubmonoid ℕ) :
    IsNumericalSemigroup M.toAddSubsemigroup ↔ M.IsNumericalSemigroup :=
  M.isNumericalSemigroup_def.symm

/-- Adjoining zero to `M.toAddSubsemigroup` recovers `M`. -/
@[simp, grind =] lemma adjoinZero_toAddSubsemigroup (M : AddSubmonoid ℕ) :
    adjoinZero M.toAddSubsemigroup = M := by
  ext n; change (n = 0 ∨ n ∈ M) ↔ n ∈ M
  exact ⟨by rintro (rfl | hn); exacts [M.zero_mem, hn], Or.inr⟩

/-- The Frobenius number of `M.toAddSubsemigroup` equals `M.numericalFrobenius`. -/
@[simp, grind =] lemma numericalFrobenius_toAddSubsemigroup (M : AddSubmonoid ℕ) :
    numericalFrobenius M.toAddSubsemigroup = M.numericalFrobenius := by
  have h1 := numericalFrobenius_add_one M.toAddSubsemigroup
  have h2 := M.numericalFrobenius_add_one
  have hiff (n : ℕ) :
      numericalFrobenius M.toAddSubsemigroup = n ↔ M.numericalFrobenius = n := by
    rw [numericalFrobenius_eq_natCast_iff, AddSubmonoid.numericalFrobenius_eq_natCast_iff]
    rfl
  by_cases ha : 0 ≤ numericalFrobenius M.toAddSubsemigroup
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ha
    exact hn.trans ((hiff n).mp hn).symm
  · by_cases hb : 0 ≤ M.numericalFrobenius
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hb
      exact ((hiff n).mpr hn).trans hn.symm
    · omega

/-- The conductor of `M.toAddSubsemigroup` equals `M.numericalConductor`. -/
@[simp, grind =] lemma numericalConductor_toAddSubsemigroup (M : AddSubmonoid ℕ) :
    numericalConductor M.toAddSubsemigroup = M.numericalConductor := by
  have h1 := numericalFrobenius_add_one M.toAddSubsemigroup
  have h2 := M.numericalFrobenius_add_one
  rw [numericalFrobenius_toAddSubsemigroup] at h1
  omega

/-- For any numerical monoid $M \le \mathbb{N}$, `M.numericalFrobenius` is the greatest element of
$\mathbb{Z} \setminus M$. -/
theorem isGreatest_compl_numericalFrobenius_monoid {M : AddSubmonoid ℕ}
    (hM : M.IsNumericalSemigroup) :
    IsGreatest ((Nat.cast '' (M : Set ℕ))ᶜ : Set ℤ) M.numericalFrobenius := by
  rw [← numericalFrobenius_toAddSubsemigroup]
  exact isGreatest_compl_numericalFrobenius ((isNumericalSemigroup_toAddSubsemigroup M).mpr hM)

end NumericalSemigroupFoundations

section BenchmarkNumericalObjects

/-- The concrete non-degenerate numerical monoid $\langle 2, 3 \rangle = \{0, 2, 3, 4, \ldots\}$. -/
def twoThreeNumericalMonoid : AddSubmonoid ℕ := AddSubmonoid.closure ({2, 3} : Set ℕ)

/-- Definitional unfolding of `twoThreeNumericalMonoid`. -/
lemma twoThreeNumericalMonoid_def :
    twoThreeNumericalMonoid = AddSubmonoid.closure ({2, 3} : Set ℕ) := rfl

/-- The submonoid $\langle 2, 3 \rangle$ is a numerical monoid. -/
theorem isNumericalSemigroup_twoThreeNumericalMonoid :
    twoThreeNumericalMonoid.IsNumericalSemigroup := by
  rw [twoThreeNumericalMonoid_def, AddSubmonoid.isNumericalSemigroup_closure_pair_iff]; decide

/-- The natural number $1$ is a gap of $\langle 2, 3 \rangle$. -/
theorem one_notMem_twoThreeNumericalMonoid : (1 : ℕ) ∉ twoThreeNumericalMonoid := by
  rw [twoThreeNumericalMonoid_def, AddSubmonoid.mem_closure_pair]
  rintro ⟨a, b, h⟩; simp only [smul_eq_mul] at h; omega

/-- The numerical monoid $\langle 2, 3 \rangle$ is proper ($\neq \top$). -/
theorem twoThreeNumericalMonoid_ne_top : twoThreeNumericalMonoid ≠ ⊤ :=
  fun h ↦ one_notMem_twoThreeNumericalMonoid (h ▸ AddSubmonoid.mem_top 1)

/-- The Frobenius number of $\langle 2, 3 \rangle$ equals $1$. -/
theorem numericalFrobenius_twoThreeNumericalMonoid :
    twoThreeNumericalMonoid.numericalFrobenius = 1 := by
  refine (AddSubmonoid.numericalFrobenius_eq_natCast_iff twoThreeNumericalMonoid 1).mpr
    ⟨one_notMem_twoThreeNumericalMonoid, fun k hk ↦ ?_⟩
  rw [twoThreeNumericalMonoid_def, AddSubmonoid.mem_closure_pair]
  by_cases hpar : k % 2 = 0
  · exact ⟨k / 2, 0, by simp only [smul_eq_mul]; omega⟩
  · exact ⟨(k - 3) / 2, 1, by simp only [smul_eq_mul]; omega⟩

/-- The conductor of $\langle 2, 3 \rangle$ equals $2$. -/
theorem numericalConductor_twoThreeNumericalMonoid :
    twoThreeNumericalMonoid.numericalConductor = 2 := by
  have h := AddSubmonoid.numericalFrobenius_add_one twoThreeNumericalMonoid
  rw [numericalFrobenius_twoThreeNumericalMonoid] at h; omega

/-- The zero-free numerical semigroup $\{2\} \cup \{n \in \mathbb{N} \mid 4 \le n\}$. -/
def evenAndAtLeastFour : AddSubsemigroup ℕ where
  carrier := {n : ℕ | n = 2 ∨ 4 ≤ n}
  add_mem' := fun {a b} ha hb ↦
    Or.inr (by rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> omega)

/-- Definitional unfolding of `evenAndAtLeastFour`. -/
lemma evenAndAtLeastFour_def :
    (evenAndAtLeastFour : Set ℕ) = {n : ℕ | n = 2 ∨ 4 ≤ n} := rfl

/-- Membership in `evenAndAtLeastFour`. -/
@[simp, grind =] lemma mem_evenAndAtLeastFour {n : ℕ} :
    n ∈ evenAndAtLeastFour ↔ n = 2 ∨ 4 ≤ n := Iff.rfl

/-- Zero does not belong to `evenAndAtLeastFour`. -/
theorem zero_notMem_evenAndAtLeastFour : (0 : ℕ) ∉ evenAndAtLeastFour := by
  simp only [mem_evenAndAtLeastFour]; omega

/-- The integer $1$ does not belong to `evenAndAtLeastFour`. -/
theorem one_notMem_evenAndAtLeastFour : (1 : ℕ) ∉ evenAndAtLeastFour := by
  simp only [mem_evenAndAtLeastFour]; omega

/-- The integer $3$ does not belong to `evenAndAtLeastFour`. -/
theorem three_notMem_evenAndAtLeastFour : (3 : ℕ) ∉ evenAndAtLeastFour := by
  simp only [mem_evenAndAtLeastFour]; omega

/-- `evenAndAtLeastFour` is a numerical semigroup. -/
theorem isNumericalSemigroup_evenAndAtLeastFour : IsNumericalSemigroup evenAndAtLeastFour :=
  isNumericalSemigroup_iff_exists_bound.mpr ⟨4, fun _ hn ↦ Or.inr hn⟩

/-- The Frobenius number of `evenAndAtLeastFour` equals $3$. -/
theorem numericalFrobenius_evenAndAtLeastFour : numericalFrobenius evenAndAtLeastFour = 3 :=
  (numericalFrobenius_eq_natCast_iff evenAndAtLeastFour 3).mpr
    ⟨three_notMem_evenAndAtLeastFour, fun _ hk ↦ Or.inr (by omega)⟩

/-- The conductor of `evenAndAtLeastFour` equals $4$. -/
theorem numericalConductor_evenAndAtLeastFour : numericalConductor evenAndAtLeastFour = 4 := by
  have h := numericalFrobenius_add_one evenAndAtLeastFour
  rw [numericalFrobenius_evenAndAtLeastFour] at h; omega

end BenchmarkNumericalObjects

section AutomorphismRigidity

private def posSum {H : AddSubsemigroup ℕ} (k : ℕ) (u : H) : H :=
  match k with
  | 0 => u
  | k + 1 => posSum k u + u

private lemma coe_posSum {H : AddSubsemigroup ℕ} (k : ℕ) (u : H) :
    (posSum k u : ℕ) = (k + 1) * (u : ℕ) := by
  induction k with
  | zero => simp only [posSum, zero_add, one_mul]
  | succ k ih =>
    change (posSum k u : ℕ) + (u : ℕ) = (k + 1 + 1) * (u : ℕ)
    rw [ih, add_one_mul (k + 1)]

private lemma map_posSum {H : AddSubsemigroup ℕ} (g : AddAut H) (k : ℕ) (u : H) :
    g (posSum k u) = posSum k (g u) := by
  induction k with
  | zero => rfl
  | succ k ih => change g (posSum k u + u) = posSum k (g u) + g u; rw [map_add, ih]

private lemma pos_apply_of_pos {H : AddSubsemigroup ℕ} (g : AddAut H) {d : H}
    (hd : 0 < (d : ℕ)) : 0 < (g d : ℕ) := by
  by_contra hle
  have hzero : (g d : ℕ) = 0 := Nat.eq_zero_of_not_pos hle
  have hgd : g (d + d) = g d := by
    apply Subtype.ext; rw [map_add]; change (g d : ℕ) + (g d : ℕ) = (g d : ℕ); omega
  have hdd : (d : ℕ) + (d : ℕ) = (d : ℕ) := congrArg Subtype.val (g.injective hgd)
  omega

private lemma strictMono_addAut {H : AddSubsemigroup ℕ} (hH : IsNumericalSemigroup H)
    (g : AddAut H) : StrictMono g := by
  intro x y hxy
  have hxylt : (x : ℕ) < (y : ℕ) := hxy
  let k := numericalConductor H
  let m := (k + 1) * (y : ℕ) - (k + 1) * (x : ℕ)
  have hk_le : (k + 1) * (x : ℕ) + (k + 1) ≤ (k + 1) * (y : ℕ) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left (k + 1) hxylt
  let d₀ : H := ⟨m, mem_of_numericalConductor_le hH (by omega)⟩
  have hsum : posSum k x + d₀ = posSum k y := by
    apply Subtype.ext; change (posSum k x : ℕ) + m = (posSum k y : ℕ)
    rw [coe_posSum, coe_posSum]; omega
  have hgsum : posSum k (g x) + g d₀ = posSum k (g y) := by
    have h1 := congrArg g hsum; rwa [map_add, map_posSum, map_posSum] at h1
  have hgval : (k + 1) * (g x : ℕ) + (g d₀ : ℕ) = (k + 1) * (g y : ℕ) := by
    have h1 := congrArg Subtype.val hgsum
    change (posSum k (g x) : ℕ) + (g d₀ : ℕ) = (posSum k (g y) : ℕ) at h1
    rwa [coe_posSum, coe_posSum] at h1
  have hgd₀_pos : 0 < (g d₀ : ℕ) := pos_apply_of_pos g (by change 0 < m; omega)
  exact (Nat.mul_lt_mul_left (a := k + 1) (by omega)).mp (by omega)

private lemma le_apply_of_strictMono {H : AddSubsemigroup ℕ} {g : H → H} (hg : StrictMono g)
    (x : H) : x ≤ g x := by
  induction hx : (x : ℕ) using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_contra hle
    have hlt : g x < x := Nat.lt_of_not_ge hle
    exact (hg hlt).not_ge (ih (g x : ℕ) (hx ▸ hlt) (g x) rfl)

/-- Every additive automorphism of a numerical semigroup $H \le \mathbb{N}$ fixes all elements. -/
theorem isNumericalSemigroup_addAut_apply {H : AddSubsemigroup ℕ} (hH : IsNumericalSemigroup H)
    (g : AddAut H) (x : H) : g x = x :=
  le_antisymm
    (by simpa only [AddEquiv.symm_apply_apply] using
      le_apply_of_strictMono (strictMono_addAut hH g.symm) (g x))
    (le_apply_of_strictMono (strictMono_addAut hH g) x)

/-- The additive automorphism group of any numerical semigroup $H \le \mathbb{N}$ is trivial. -/
theorem isNumericalSemigroup_subsingleton_addAut {H : AddSubsemigroup ℕ}
    (hH : IsNumericalSemigroup H) : Subsingleton (AddAut H) :=
  ⟨fun f g ↦ AddEquiv.ext fun x ↦
    (isNumericalSemigroup_addAut_apply hH f x).trans
      (isNumericalSemigroup_addAut_apply hH g x).symm⟩

/-- Canonical additive equivalence between $M \le \mathbb{N}$ and `M.toAddSubsemigroup`. -/
def addEquivToAddSubsemigroup (M : AddSubmonoid ℕ) : M ≃+ M.toAddSubsemigroup where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Evaluation of `addEquivToAddSubsemigroup` on underlying natural numbers. -/
@[simp, grind =] lemma coe_addEquivToAddSubsemigroup_apply (M : AddSubmonoid ℕ) (x : M) :
    ((addEquivToAddSubsemigroup M x : M.toAddSubsemigroup) : ℕ) = (x : ℕ) := rfl

/-- Evaluation of `(addEquivToAddSubsemigroup M).symm` on underlying natural numbers. -/
@[simp, grind =]
lemma coe_addEquivToAddSubsemigroup_symm_apply (M : AddSubmonoid ℕ) (x : M.toAddSubsemigroup) :
    (((addEquivToAddSubsemigroup M).symm x : M) : ℕ) = (x : ℕ) := rfl

/-- Every additive automorphism of a numerical monoid $H \le \mathbb{N}$ fixes all elements. -/
theorem isNumericalSemigroup_monoid_addAut_apply {H : AddSubmonoid ℕ} (hH : H.IsNumericalSemigroup)
    (g : AddAut H) (x : H) : g x = x := by
  let g' : AddAut H.toAddSubsemigroup :=
    (addEquivToAddSubsemigroup H).symm.trans (g.trans (addEquivToAddSubsemigroup H))
  have hH' := (isNumericalSemigroup_toAddSubsemigroup H).mpr hH
  exact (addEquivToAddSubsemigroup H).injective
    (isNumericalSemigroup_addAut_apply hH' g' (addEquivToAddSubsemigroup H x))

/-- The additive automorphism group of any numerical monoid $H \le \mathbb{N}$ is trivial. -/
theorem isNumericalSemigroup_monoid_subsingleton_addAut {H : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) : Subsingleton (AddAut H) :=
  ⟨fun f g ↦ AddEquiv.ext fun x ↦
    (isNumericalSemigroup_monoid_addAut_apply hH f x).trans
      (isNumericalSemigroup_monoid_addAut_apply hH g x).symm⟩

end AutomorphismRigidity

section ThresholdSubmonoids

/-- Threshold submonoid $H_y = \{0\} \cup \{h \in H \mid y \le h\}$ for $H \le \mathbb{N}$. -/
def tailSubmonoid (H : AddSubmonoid ℕ) (y : H) : AddSubmonoid H where
  carrier := {h : H | h = 0 ∨ y ≤ h}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro a b (rfl | ha) (rfl | hb)
    · exact Or.inl (add_zero 0)
    · exact Or.inr (by simpa only [zero_add] using hb)
    · exact Or.inr (by simpa only [add_zero] using ha)
    · refine Or.inr ?_
      have hay : (y : ℕ) ≤ (a : ℕ) := ha
      change (y : ℕ) ≤ (a : ℕ) + (b : ℕ); omega

/-- Definitional unfolding of `tailSubmonoid`. -/
lemma tailSubmonoid_def (H : AddSubmonoid ℕ) (y : H) :
    (tailSubmonoid H y : Set H) = {h : H | h = 0 ∨ y ≤ h} := rfl

/-- Underlying set of `tailSubmonoid H y`. -/
@[simp, grind =] lemma coe_tailSubmonoid (H : AddSubmonoid ℕ) (y : H) :
    (tailSubmonoid H y : Set H) = {h : H | h = 0 ∨ y ≤ h} := rfl

/-- Membership in `tailSubmonoid H y`. -/
@[simp, grind =] lemma mem_tailSubmonoid {H : AddSubmonoid ℕ} {y h : H} :
    h ∈ tailSubmonoid H y ↔ h = 0 ∨ y ≤ h := Iff.rfl

/-- Every threshold $y \in H$ belongs to `tailSubmonoid H y`. -/
lemma self_mem_tailSubmonoid (H : AddSubmonoid ℕ) (y : H) : y ∈ tailSubmonoid H y := Or.inr le_rfl

/-- Punctured threshold submonoid $H_y^\ast = H_y \setminus \{y\}$ for $y \neq 0$ in $H$. -/
def puncturedTailSubmonoid (H : AddSubmonoid ℕ) (y : H) (hy : y ≠ 0) : AddSubmonoid H where
  carrier := (tailSubmonoid H y : Set H) \ {y}
  zero_mem' := ⟨(tailSubmonoid H y).zero_mem, fun h0y ↦ hy (Set.mem_singleton_iff.mp h0y).symm⟩
  add_mem' := by
    rintro a b ⟨ha, hay⟩ ⟨hb, hby⟩
    refine ⟨(tailSubmonoid H y).add_mem ha hb, fun hab ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hay hby hab
    rcases ha with rfl | hya
    · exact hby ((zero_add b).symm.trans hab)
    · have hlt : (y : ℕ) < (a : ℕ) := lt_of_le_of_ne hya fun h ↦ hay (Subtype.ext h.symm)
      have heq : (a : ℕ) + (b : ℕ) = (y : ℕ) := congrArg Subtype.val hab
      omega

/-- Definitional unfolding of `puncturedTailSubmonoid`. -/
lemma puncturedTailSubmonoid_def (H : AddSubmonoid ℕ) (y : H) (hy : y ≠ 0) :
    (puncturedTailSubmonoid H y hy : Set H) = (tailSubmonoid H y : Set H) \ {y} := rfl

/-- Underlying set of `puncturedTailSubmonoid H y hy`. -/
@[simp, grind =] lemma coe_puncturedTailSubmonoid (H : AddSubmonoid ℕ) (y : H) (hy : y ≠ 0) :
    (puncturedTailSubmonoid H y hy : Set H) = (tailSubmonoid H y : Set H) \ {y} := rfl

/-- Membership in `puncturedTailSubmonoid H y hy`. -/
@[simp, grind =] lemma mem_puncturedTailSubmonoid {H : AddSubmonoid ℕ} {y h : H} (hy : y ≠ 0) :
    h ∈ puncturedTailSubmonoid H y hy ↔ h = 0 ∨ y < h := by
  change (h ∈ tailSubmonoid H y ∧ h ≠ y) ↔ h = 0 ∨ y < h
  rw [mem_tailSubmonoid]
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl | hyh, hney⟩; exacts [Or.inl rfl, Or.inr (lt_of_le_of_ne hyh hney.symm)]
  · rintro (rfl | hlt); exacts [⟨Or.inl rfl, hy.symm⟩, ⟨Or.inr hlt.le, hlt.ne'⟩]

/-- For any additive submonoid $H \le \mathbb{N}$, $X \in \mathcal{P}_0(H)$, and non-zero $y \in H$,
$y \in X$ holds if and only if $H_y + X = H_y^\ast + X$ in $\mathcal{P}_0(H)$. -/
theorem mem_iff_tailSubmonoid_add_eq {H : AddSubmonoid ℕ}
    (X : ReducedAddPowerMonoid H) {y : H} (hy : y ≠ 0) :
    y ∈ X ↔
      ReducedAddPowerMonoid.ofAddSubmonoid (tailSubmonoid H y) + X =
        ReducedAddPowerMonoid.ofAddSubmonoid (puncturedTailSubmonoid H y hy) + X := by
  constructor
  · intro hyX
    apply le_antisymm
    · rintro z hz
      obtain ⟨h, hh, x, hx, rfl⟩ := ReducedAddPowerMonoid.mem_add.mp hz
      rw [ReducedAddPowerMonoid.mem_ofAddSubmonoid] at hh
      by_cases hhy : h = y
      · subst hhy
        by_cases hx0 : x = 0
        · subst hx0
          exact ReducedAddPowerMonoid.mem_add.mpr
            ⟨0, ReducedAddPowerMonoid.mem_ofAddSubmonoid.mpr
              (puncturedTailSubmonoid H h hy).zero_mem,
              h, hyX, by rw [zero_add, add_zero]⟩
        · have hx_pos : 0 < (x : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hx0 (Subtype.ext h0)
          have hlt : h < h + x := by change (h : ℕ) < (h : ℕ) + (x : ℕ); omega
          exact ReducedAddPowerMonoid.mem_add.mpr
            ⟨h + x, ReducedAddPowerMonoid.mem_ofAddSubmonoid.mpr
              ((mem_puncturedTailSubmonoid hy).mpr (Or.inr hlt)),
              0, X.zero_mem, add_zero (h + x)⟩
      · exact ReducedAddPowerMonoid.mem_add.mpr
          ⟨h, ReducedAddPowerMonoid.mem_ofAddSubmonoid.mpr ⟨hh, hhy⟩, x, hx, rfl⟩
    · exact ReducedAddPowerMonoid.add_subset_add
        (by simp only [ReducedAddPowerMonoid.coe_ofAddSubmonoid,
          coe_puncturedTailSubmonoid, Set.sdiff_subset])
        Set.Subset.rfl
  · intro heq
    have hy_mem : y ∈ ReducedAddPowerMonoid.ofAddSubmonoid (tailSubmonoid H y) + X :=
      ReducedAddPowerMonoid.mem_add.mpr
        ⟨y, ReducedAddPowerMonoid.mem_ofAddSubmonoid.mpr (self_mem_tailSubmonoid H y),
          0, X.zero_mem, add_zero y⟩
    rw [heq] at hy_mem
    obtain ⟨h, hh, x, hx, hhx⟩ := ReducedAddPowerMonoid.mem_add.mp hy_mem
    rw [ReducedAddPowerMonoid.mem_ofAddSubmonoid, mem_puncturedTailSubmonoid hy] at hh
    rcases hh with rfl | hlt
    · rw [zero_add] at hhx; exact hhx ▸ hx
    · exfalso
      have hlt_nat : (y : ℕ) < (h : ℕ) := hlt
      have heq_nat : (h : ℕ) + (x : ℕ) = (y : ℕ) := congrArg Subtype.val hhx
      omega

end ThresholdSubmonoids

end Papers.arxiv_2604_26901
