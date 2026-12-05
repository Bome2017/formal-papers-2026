module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Bašić, "On uniquely colorable
   Cayley graphs", arXiv:2609.03184 (v1), https://arxiv.org/abs/2609.03184. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.IntegralCirculant
public import PaperLib.Combinatorics.SimpleGraph.UniqueColoring
public import PaperLib.Combinatorics.SpectralGraph.CirculantSpectrum
public import PaperLib.GroupTheory.GeometricGroupTheory.CayleyGraph
public import Mathlib.GroupTheory.Coset.Basic

/-!
# Preliminaries and Core Graph Families for Uniquely Colorable Cayley Graphs

This module establishes the shared definitions and preliminary results for the formalization of
Milan Bašić, *"On uniquely colorable Cayley graphs"*, `arXiv:2609.03184v1` (`arXiv:2609.03184`),
under standard Lean axioms:

1. **Ramanujan sum preliminaries (`\label{sec:1}`, `\label{ramanujan}`, `\label{ldef}`)**:
   Hölder evaluation and reflection symmetry `c(j, n) = c(n - j, n)` of `ZMod.intRamanujanSum`.
2. **The integral circulant graph family `G_p = ICG_{12p}({2, p})` (`gpGraph`) and principal
   mod-`3` classes (`principalClass`, `principalClassFinset`)**: cardinality `4p`, pairwise
   disjointness, vertex-set partition, independence of each class, the canonical proper
   `3`-coloring `gpPrincipalColoring`, connectedness, non-bipartiteness, and exact chromatic
   number `χ(G_p) = 3` for every prime `p ≥ 5`.
3. **Complement-subgroup Cayley graphs (`cayleyComplSubgroup`) and left-coset subgroup generation
   (`IsLeftCosetOf`)**: looplessness, inverse symmetry, adjacency characterization
   `x * y⁻¹ ∉ U`, and canonical uniqueness of the generating subgroup of any left coset.

## Main declarations

* `Papers.«arxiv-2609.03184».intRamanujanSum_holder_nat`,
  `Papers.«arxiv-2609.03184».intRamanujanSum_symm_sub`
* `Papers.«arxiv-2609.03184».gpDivisors`, `Papers.«arxiv-2609.03184».gpGraph`,
  `Papers.«arxiv-2609.03184».principalClass`, `Papers.«arxiv-2609.03184».principalClassFinset`,
  `Papers.«arxiv-2609.03184».gpPrincipalColoring`,
  `Papers.«arxiv-2609.03184».connected_gpGraph`,
  `Papers.«arxiv-2609.03184».not_isBipartite_gpGraph`,
  `Papers.«arxiv-2609.03184».chromaticNumber_gpGraph`
* `Papers.«arxiv-2609.03184».cayleyComplSubgroup`,
  `Papers.«arxiv-2609.03184».IsLeftCosetOf`,
  `Papers.«arxiv-2609.03184».eq_of_isLeftCosetOf`

## Source correspondence

Corresponds to `DML-Template.tex` (`arXiv:2609.03184v1`):
* Preliminaries (`\label{sec:1}`, `DML-Template.tex:166-209`, `\label{ramanujan}`, `\label{ldef}`):
  `intRamanujanSum_holder_nat`, `intRamanujanSum_symm_sub`.
* Section 3 setup (`DML-Template.tex:237, 274-277`): `gpDivisors`, `gpGraph`, `principalClass`,
  `principalClassFinset`, `gpPrincipalColoring`, `connected_gpGraph`, `not_isBipartite_gpGraph`,
  `chromaticNumber_gpGraph`.
* Section 4 setup (`DML-Template.tex:440-460`): `cayleyComplSubgroup`,
  `one_notMem_compl_subgroup`, `inv_compl_subgroup`, `IsLeftCosetOf`, `eq_of_isLeftCosetOf`.

## Formalization notes

None in this module (see `Papers/arxiv-2609.03184/README.md` under `## Formalization Notes`).
-/

public section

open scoped BigOperators ArithmeticFunction

namespace Papers.arxiv_2609_03184

/-! ### 1. Ramanujan Sum Preliminaries -/

/-- Natural-argument Hölder formula for the integer Ramanujan sum:
`c(j, n) = μ(n / gcd(j, n)) * (φ(n) / φ(n / gcd(j, n)))` for `n ≥ 1`. -/
theorem intRamanujanSum_holder_nat (n : ℕ) [NeZero n] (j : ℕ) :
    ZMod.intRamanujanSum n j =
      ArithmeticFunction.moebius (n / Nat.gcd j n) *
        ((n.totient / (n / Nat.gcd j n).totient : ℕ) : ℤ) := by
  simpa [Int.gcd_natCast_natCast] using ZMod.intRamanujanSum_eq_holder (N := n) (j : ℤ)

/-- Symmetry `c(n - j, n) = c(j, n)` of the Ramanujan sum for `0 ≤ j ≤ n`. -/
theorem intRamanujanSum_symm_sub {n j : ℕ} (hj : j ≤ n) :
    ZMod.intRamanujanSum n ((n - j : ℕ) : ℤ) = ZMod.intRamanujanSum n (j : ℤ) := by
  have hsub : ((n - j : ℕ) : ℤ) = -(j : ℤ) + 1 * (n : ℤ) := by omega
  rw [hsub, ZMod.intRamanujanSum_add_mul_right, ZMod.intRamanujanSum_neg_right]

/-! ### 2. The Integral Circulant Family `G_p = ICG_{12p}({2, p})` and Principal Classes -/

/-- Defining divisor finset `{2, p}` of `G_p = ICG_{12p}({2, p})`. -/
def gpDivisors (p : ℕ) : Finset ℕ :=
  {2, p}

/-- Definitional expansion of `gpDivisors`. -/
theorem gpDivisors_def (p : ℕ) : gpDivisors p = {2, p} := by
  rfl

/-- Membership characterization for `gpDivisors`. -/
@[simp, grind =]
theorem mem_gpDivisors_iff {p d : ℕ} : d ∈ gpDivisors p ↔ d = 2 ∨ d = p := by
  rw [gpDivisors_def]
  simp

/-- Coercion of `gpDivisors p` to `Set ℕ`. -/
@[simp]
theorem coe_gpDivisors (p : ℕ) : ((gpDivisors p : Finset ℕ) : Set ℕ) = {2, p} := by
  rw [gpDivisors_def]
  simp

/-- Proper-divisor condition `d ∣ 12p ∧ d < 12p` for every `d ∈ gpDivisors p` when `2 ≤ p`. -/
theorem gpDivisors_dvd_and_lt {p : ℕ} (hp : 2 ≤ p) :
    ∀ d ∈ gpDivisors p, d ∣ 12 * p ∧ d < 12 * p := by
  intro d hd
  rcases mem_gpDivisors_iff.mp hd with rfl | rfl
  · exact ⟨⟨6 * p, by ring⟩, by omega⟩
  · exact ⟨⟨12, by ring⟩, by omega⟩

/-- For any odd prime `p`, `gcd(2, p) = 1`, so `(gpDivisors p).gcd id = 1`. -/
theorem gpDivisors_gcd_eq_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (gpDivisors p).gcd id = 1 := by
  have hd2 : (gpDivisors p).gcd id ∣ 2 := Finset.gcd_dvd (by simp)
  have hdp : (gpDivisors p).gcd id ∣ p := Finset.gcd_dvd (by simp)
  have hcop : Nat.Coprime 2 p :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2p ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
  exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd2 hdp)

/-- The integral circulant graph `G_p = ICG_{12p}({2, p})` on vertex set `ZMod (12 * p)`. -/
def gpGraph (p : ℕ) [NeZero (12 * p)] : SimpleGraph (ZMod (12 * p)) :=
  SimpleGraph.icgGraph (12 * p) ({2, p} : Set ℕ)

/-- Definitional expansion of `gpGraph`. -/
theorem gpGraph_def (p : ℕ) [NeZero (12 * p)] :
    gpGraph p = SimpleGraph.icgGraph (12 * p) ({2, p} : Set ℕ) := by
  rfl

/-- `DecidableRel` instance for `(gpGraph p).Adj`. -/
instance instDecidableRelGpGraphAdj (p : ℕ) [NeZero (12 * p)] :
    DecidableRel (gpGraph p).Adj := by
  rw [gpGraph_def]
  infer_instance

/-- Rewrites `gpGraph p` using `(gpDivisors p : Set ℕ)`. -/
theorem gpGraph_eq_icgGraph_gpDivisors (p : ℕ) [NeZero (12 * p)] :
    gpGraph p = SimpleGraph.icgGraph (12 * p) (gpDivisors p : Set ℕ) := by
  rw [gpGraph_def, coe_gpDivisors]

/-- Adjacency characterization in `gpGraph p`: distinct `x, y : ZMod (12 * p)` are adjacent iff
`Nat.gcd (x - y).val (12 * p) = 2` or `p`. -/
@[simp, grind =]
theorem gpGraph_adj {p : ℕ} [NeZero (12 * p)] {x y : ZMod (12 * p)} :
    (gpGraph p).Adj x y ↔
      x ≠ y ∧ (Nat.gcd (x - y).val (12 * p) = 2 ∨ Nat.gcd (x - y).val (12 * p) = p) := by
  rw [gpGraph_def, SimpleGraph.icgGraph_adj]
  simp

/-- `gpGraph p` expressed as a loopless symmetric `SimpleGraph.circulantGraph` on `ZMod (12 * p)`.
-/
theorem gpGraph_eq_circulantGraph (p : ℕ) [NeZero (12 * p)] :
    gpGraph p =
      SimpleGraph.circulantGraph
        {z : ZMod (12 * p) | Nat.gcd z.val (12 * p) ∈ ({2, p} : Set ℕ)} := by
  rw [gpGraph_def, SimpleGraph.icgGraph_eq_circulantGraph]

/-- The `i`-th principal mod-`3` vertex class `C_i = {x ∈ ZMod (12p) | x.val % 3 = i.val}` for
`i : Fin 3`. -/
def principalClass (p : ℕ) (i : Fin 3) : Set (ZMod (12 * p)) :=
  {x : ZMod (12 * p) | x.val % 3 = i.val}

/-- Definitional expansion of `principalClass`. -/
theorem principalClass_def (p : ℕ) (i : Fin 3) :
    principalClass p i = {x : ZMod (12 * p) | x.val % 3 = i.val} := by
  rfl

/-- Membership characterization for `principalClass`. -/
@[simp, grind =]
theorem mem_principalClass_iff {p : ℕ} {i : Fin 3} {x : ZMod (12 * p)} :
    x ∈ principalClass p i ↔ x.val % 3 = i.val := by
  rw [principalClass_def]
  rfl

/-- Characterization of `principalClass p i` via `ZMod.castHom` to `ZMod 3`. -/
theorem mem_principalClass_iff_castHom {p : ℕ} [NeZero (12 * p)] {i : Fin 3}
    {x : ZMod (12 * p)} :
    x ∈ principalClass p i ↔
      ZMod.castHom (dvd_mul_of_dvd_left (by decide : 3 ∣ 12) p) (ZMod 3) x =
        (i.val : ZMod 3) := by
  rw [mem_principalClass_iff]
  have hx : ZMod.castHom (dvd_mul_of_dvd_left (by decide : 3 ∣ 12) p) (ZMod 3) x =
      (x.val : ZMod 3) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  rw [hx]
  constructor
  · intro h
    have hmod : ((x.val % 3 : ℕ) : ZMod 3) = (i.val : ZMod 3) := congrArg Nat.cast h
    rwa [ZMod.natCast_mod] at hmod
  · intro h
    have hval := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt i.isLt] at hval

/-- Finite-set version of the `i`-th principal class `C_i` in `ZMod (12 * p)`. -/
def principalClassFinset (p : ℕ) [NeZero (12 * p)] (i : Fin 3) : Finset (ZMod (12 * p)) :=
  Finset.univ.filter (fun x : ZMod (12 * p) ↦ x.val % 3 = i.val)

/-- Definitional characterization of `principalClassFinset`. -/
theorem principalClassFinset_def (p : ℕ) [NeZero (12 * p)] (i : Fin 3) :
    principalClassFinset p i =
      Finset.univ.filter (fun x : ZMod (12 * p) ↦ x.val % 3 = i.val) := by
  rfl

/-- Membership in `principalClassFinset p i`. -/
@[simp, grind =]
theorem mem_principalClassFinset_iff {p : ℕ} [NeZero (12 * p)] {i : Fin 3}
    {x : ZMod (12 * p)} :
    x ∈ principalClassFinset p i ↔ x.val % 3 = i.val := by
  rw [principalClassFinset_def, Finset.mem_filter]
  simp

/-- Coercion of `principalClassFinset p i` to `Set (ZMod (12 * p))`. -/
@[simp]
theorem coe_principalClassFinset (p : ℕ) [NeZero (12 * p)] (i : Fin 3) :
    ((principalClassFinset p i : Finset (ZMod (12 * p))) : Set (ZMod (12 * p))) =
      principalClass p i := by
  ext x
  simp

/-- Explicit bijection `Fin (4 * p) ≃ principalClassFinset p i` given by `k ↦ 3 * k + i`. -/
theorem card_principalClassFinset {p : ℕ} [NeZero (12 * p)] (i : Fin 3) :
    (principalClassFinset p i).card = 4 * p := by
  have hp_pos : 0 < p := by
    have h12p : 0 < 12 * p := NeZero.pos (12 * p)
    omega
  rw [principalClassFinset_def]
  symm
  rw [← Finset.card_fin (4 * p)]
  refine Finset.card_bij (fun (k : Fin (4 * p)) _ ↦ ((3 * k.val + i.val : ℕ) : ZMod (12 * p)))
    (fun k _ ↦ ?_) (fun k₁ _ k₂ _ heq ↦ ?_) (fun x hx ↦ ?_)
  · have hlt : 3 * k.val + i.val < 12 * p := by omega
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [ZMod.val_natCast_of_lt hlt]
    omega
  · have hlt₁ : 3 * k₁.val + i.val < 12 * p := by omega
    have hlt₂ : 3 * k₂.val + i.val < 12 * p := by omega
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
    exact Fin.ext (by omega)
  · rw [Finset.mem_filter] at hx
    have hlt : x.val < 12 * p := ZMod.val_lt x
    have hq_lt : x.val / 3 < 4 * p := by omega
    refine ⟨⟨x.val / 3, hq_lt⟩, Finset.mem_univ _, ?_⟩
    have hdecomp : 3 * (x.val / 3) + i.val = x.val := by omega
    simp [hdecomp]

/-- Distinct principal classes `principalClass p i` and `principalClass p j` are disjoint. -/
theorem disjoint_principalClass {p : ℕ} {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (principalClass p i) (principalClass p j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  rw [mem_principalClass_iff] at hxi hxj
  exact hij (Fin.ext (hxi.symm.trans hxj))

/-- The three principal classes `C_0, C_1, C_2` cover `ZMod (12 * p)`. -/
theorem iUnion_principalClass (p : ℕ) :
    (⋃ i : Fin 3, principalClass p i) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, mem_principalClass_iff, Set.mem_univ, iff_true]
  exact ⟨⟨x.val % 3, Nat.mod_lt _ (by decide)⟩, rfl⟩

/-- Every vertex `x : ZMod (12 * p)` belongs to the unique principal class `⟨x.val % 3, _⟩`. -/
theorem mem_principalClass_mod (p : ℕ) (x : ZMod (12 * p)) :
    x ∈ principalClass p ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩ := by
  simp

/-- For any prime `p ≥ 5`, each principal class `principalClass p i` is an independent set in
`gpGraph p`. -/
theorem isIndepSet_principalClass {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p)
    (i : Fin 3) :
    (gpGraph p).IsIndepSet (principalClass p i) := by
  intro x hx y hy _ hadj
  have hcast := (mem_principalClass_iff_castHom.mp hx).trans
    (mem_principalClass_iff_castHom.mp hy).symm
  let π₃ := ZMod.castHom (dvd_mul_of_dvd_left (by decide : 3 ∣ 12) p) (ZMod 3)
  have hsub0 : π₃ (x - y) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hcast
  have h3_dvd_val : 3 ∣ (x - y).val := by
    have hnat : ((x - y).val : ZMod 3) = 0 := by
      rw [← map_natCast π₃, ZMod.natCast_zmod_val]
      exact hsub0
    exact (ZMod.natCast_eq_zero_iff _ 3).mp hnat
  have h3_dvd_gcd : 3 ∣ Nat.gcd (x - y).val (12 * p) :=
    Nat.dvd_gcd h3_dvd_val (dvd_mul_of_dvd_left (by decide : 3 ∣ 12) p)
  rcases (gpGraph_adj.mp hadj).2 with h2 | hp_eq
  · rw [h2] at h3_dvd_gcd
    omega
  · rw [hp_eq] at h3_dvd_gcd
    have h3eq : 3 = p := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h3_dvd_gcd
    omega

/-- The canonical proper `3`-coloring of `gpGraph p` (`p ≥ 5` prime) assigning `x ↦ x.val % 3`. -/
def gpPrincipalColoring {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    (gpGraph p).Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk (fun x : ZMod (12 * p) ↦ ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩)
    fun {x y} hadj heq ↦
      isIndepSet_principalClass hp hp5 ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩
        (mem_principalClass_mod p x)
        (by simpa [mem_principalClass_iff] using congrArg Fin.val heq.symm) hadj.ne hadj

/-- Color class `i` of `gpPrincipalColoring` equals `principalClass p i`. -/
@[simp]
theorem colorClass_gpPrincipalColoring {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p)
    (i : Fin 3) :
    (gpPrincipalColoring hp hp5).colorClass i = principalClass p i := by
  ext x
  change (⟨x.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = i ↔ x ∈ principalClass p i
  rw [Fin.ext_iff, mem_principalClass_iff]

/-- The set of color classes of `gpPrincipalColoring` is `Set.range (principalClass p)`. -/
theorem colorClasses_gpPrincipalColoring {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    (gpPrincipalColoring hp hp5).colorClasses = Set.range (principalClass p) := by
  ext s
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨gpPrincipalColoring hp hp5 x, ?_⟩
    rw [← colorClass_gpPrincipalColoring hp hp5]
    rfl
  · rintro ⟨i, rfl⟩
    have hpos : 0 < (principalClassFinset p i).card := by
      rw [card_principalClassFinset i]
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have hcol : gpPrincipalColoring hp hp5 x = i := by
      ext
      exact mem_principalClassFinset_iff.mp hx
    rw [← colorClass_gpPrincipalColoring hp hp5 i, ← hcol]
    exact (gpPrincipalColoring hp hp5).mem_colorClasses

/-- For every prime `p ≥ 5`, `gpGraph p` is connected (`gcd(2, p) = 1`). -/
theorem connected_gpGraph {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    (gpGraph p).Connected := by
  rw [gpGraph_eq_icgGraph_gpDivisors,
    SimpleGraph.connected_icgGraph_iff (by omega) (gpDivisors p)
      (gpDivisors_dvd_and_lt (by omega))]
  exact gpDivisors_gcd_eq_one hp (by omega)

/-- For every prime `p ≥ 5`, `gpGraph p` is not bipartite because `12p` is even and `2 ∈ {2, p}`
is even. -/
theorem not_isBipartite_gpGraph {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ (gpGraph p).IsBipartite := by
  rw [gpGraph_eq_icgGraph_gpDivisors,
    SimpleGraph.isBipartite_icgGraph_iff_of_connected (gpDivisors p)
      (gpDivisors_dvd_and_lt (by omega)) (gpDivisors_gcd_eq_one hp (by omega))]
  rintro ⟨_, hodd⟩
  have hodd2 : Odd 2 := hodd 2 (by simp)
  exact (by decide : ¬ Odd 2) hodd2

/-- For every prime `p ≥ 5`, the chromatic number of `gpGraph p` is `3`. -/
theorem chromaticNumber_gpGraph {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    (gpGraph p).chromaticNumber = 3 := by
  have hcol3 : (gpGraph p).Colorable 3 := ⟨gpPrincipalColoring hp hp5⟩
  have hle3 : (gpGraph p).chromaticNumber ≤ (3 : ℕ) := hcol3.chromaticNumber_le
  have hge3 : ((3 : ℕ) : ℕ∞) ≤ (gpGraph p).chromaticNumber := by
    rw [SimpleGraph.le_chromaticNumber_iff_colorable]
    intro k hk
    by_contra hlt
    have hk_le : k ≤ 2 := by omega
    exact not_isBipartite_gpGraph hp hp5 (hk.mono hk_le)
  exact le_antisymm hle3 hge3

/-! ### 3. Complement-Subgroup Cayley Graphs and Left-Coset Subgroups -/

section NonabelianPreliminaries

open scoped Pointwise

variable {Γ : Type*} [Group Γ]

/-- The undirected Cayley graph `Cay(Γ, Γ \ U)` on a multiplicative group `Γ` with connection set
`Γ \ U` (`SimpleGraph.rightCayley ((U : Set Γ)ᶜ)`). -/
def cayleyComplSubgroup (U : Subgroup Γ) : SimpleGraph Γ :=
  SimpleGraph.rightCayley ((U : Set Γ)ᶜ)

/-- Definitional expansion of `cayleyComplSubgroup`. -/
theorem cayleyComplSubgroup_def (U : Subgroup Γ) :
    cayleyComplSubgroup U = SimpleGraph.rightCayley ((U : Set Γ)ᶜ) := by
  rfl

/-- The identity `1 : Γ` does not belong to `(U : Set Γ)ᶜ`. -/
theorem one_notMem_compl_subgroup (U : Subgroup Γ) :
    (1 : Γ) ∉ ((U : Set Γ)ᶜ) := by
  simp [U.one_mem]

/-- The connection set `(U : Set Γ)ᶜ` is closed under inversion (`S⁻¹ = S`). -/
theorem inv_compl_subgroup (U : Subgroup Γ) :
    ((U : Set Γ)ᶜ)⁻¹ = ((U : Set Γ)ᶜ) := by
  ext x
  simp

/-- Two vertices `x, y : Γ` are adjacent in `cayleyComplSubgroup U` if and only if
`x * y⁻¹ ∉ U`. -/
@[simp, grind =]
theorem cayleyComplSubgroup_adj {U : Subgroup Γ} {x y : Γ} :
    (cayleyComplSubgroup U).Adj x y ↔ x * y⁻¹ ∉ U := by
  rw [cayleyComplSubgroup_def, SimpleGraph.rightCayley_adj_of_symm (inv_compl_subgroup U)]
  simp only [Set.mem_compl_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨_, hyx⟩ hxy
    apply hyx
    have hinv : (x * y⁻¹)⁻¹ = y * x⁻¹ := by simp [mul_inv_rev]
    rw [← hinv]
    exact U.inv_mem hxy
  · intro hxy
    refine ⟨fun heq ↦ hxy ?_, fun hyx ↦ hxy ?_⟩
    · subst heq; simp [U.one_mem]
    · have hinv : (y * x⁻¹)⁻¹ = x * y⁻¹ := by simp [mul_inv_rev]
      rw [← hinv]
      exact U.inv_mem hyx

/-- Two vertices `x, y : Γ` are non-adjacent in `cayleyComplSubgroup U` iff `x * y⁻¹ ∈ U`. -/
theorem cayleyComplSubgroup_not_adj {U : Subgroup Γ} {x y : Γ} :
    ¬ (cayleyComplSubgroup U).Adj x y ↔ x * y⁻¹ ∈ U := by
  rw [cayleyComplSubgroup_adj, not_not]

/-- `IsLeftCosetOf K H` holds when `K ⊆ Γ` is a left coset `g H = (g * ·) '' H` of the subgroup
`H ≤ Γ`. -/
def IsLeftCosetOf (K : Set Γ) (H : Subgroup Γ) : Prop :=
  ∃ g : Γ, K = (fun h : Γ ↦ g * h) '' (H : Set Γ)

/-- Definitional expansion of `IsLeftCosetOf`. -/
theorem isLeftCosetOf_def (K : Set Γ) (H : Subgroup Γ) :
    IsLeftCosetOf K H = ∃ g : Γ, K = (fun h : Γ ↦ g * h) '' (H : Set Γ) := by
  rfl

/-- Equivalence characterization of `IsLeftCosetOf`. -/
@[simp, grind =]
theorem isLeftCosetOf_iff {K : Set Γ} {H : Subgroup Γ} :
    IsLeftCosetOf K H ↔ ∃ g : Γ, K = (fun h : Γ ↦ g * h) '' (H : Set Γ) :=
  Iff.rfl

/-- Characterization of `IsLeftCosetOf` via Mathlib's canonical pointwise left-coset action
`g • (H : Set Γ)`. -/
theorem isLeftCosetOf_iff_smul {K : Set Γ} {H : Subgroup Γ} :
    IsLeftCosetOf K H ↔ open scoped Pointwise in ∃ g : Γ, K = g • (H : Set Γ) := by
  rfl

/-- **Uniqueness of the generating subgroup of a left coset**: if `K = g₁ H₁` and `K = g₂ H₂`,
then `H₁ = H₂`. -/
theorem eq_of_isLeftCosetOf {K : Set Γ} {H₁ H₂ : Subgroup Γ}
    (h₁ : IsLeftCosetOf K H₁) (h₂ : IsLeftCosetOf K H₂) :
    H₁ = H₂ := by
  obtain ⟨g₁, hg₁⟩ := h₁
  obtain ⟨g₂, hg₂⟩ := h₂
  have hg₁_mem : g₁ ∈ K := by
    rw [hg₁]
    exact ⟨1, H₁.one_mem, mul_one g₁⟩
  rw [hg₂] at hg₁_mem
  obtain ⟨u, hu, hgu⟩ := hg₁_mem
  dsimp only at hgu
  ext x
  constructor
  · intro hx
    have hgx : g₁ * x ∈ K := by
      rw [hg₁]
      exact ⟨x, hx, rfl⟩
    rw [hg₂] at hgx
    obtain ⟨y, hy, hgy⟩ := hgx
    dsimp only at hgy
    have hux : u * x = y := mul_left_cancel (a := g₂) (by rw [← mul_assoc, hgu, hgy])
    have hx_eq : x = u⁻¹ * y := eq_inv_mul_of_mul_eq hux
    rw [hx_eq]
    exact H₂.mul_mem (H₂.inv_mem hu) hy
  · intro hx
    have hux : g₁ * x ∈ K := by
      rw [hg₂]
      refine ⟨u * x, H₂.mul_mem hu hx, ?_⟩
      dsimp only
      rw [← mul_assoc, hgu]
    rw [hg₁] at hux
    obtain ⟨y, hy, hgy⟩ := hux
    dsimp only at hgy
    exact mul_left_cancel hgy ▸ hy

end NonabelianPreliminaries

end Papers.arxiv_2609_03184
