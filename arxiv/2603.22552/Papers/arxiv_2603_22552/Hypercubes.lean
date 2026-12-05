module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anushka Tonapi and Dana Paquin,
   "On Coprime-Preserving Transformations and Dynamic Coprime Labeling" ("Dynamic Coprime
   Labeling: A Novel Framework for Time-Sensitive Networks"), arXiv:2603.22552 (v1),
   https://arxiv.org/abs/2603.22552v1. Original paper copyright (c) 2026 Anushka Tonapi and Dana
   Paquin, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_22552.Dynamics

/-!
# Non-Injective Maps, Hypercube Bipartition, Bipartite DCLs, and Figure 5

This module formalizes non-injective coprime-preserving transformations and Section 5 of Anushka
Tonapi and Dana Paquin, *Dynamic Coprime Labeling: A Novel Framework for Time-Sensitive Networks*
(`arXiv:2603.22552v1`, `Tonapi.tex`), verified under standard Lean axioms:

1. **Non-injective coprime-preserving maps on `ℕ+`**:
   The constant map `fun _ ↦ 1` (`isCoprimePreserving_const_one`) and the parity-collapse map
   `parityCollapseDCLMap` (`2 ∣ x ↦ 2`, `2 ∤ x ↦ 1`; `isCoprimePreserving_parityCollapseDCLMap`).
2. **Hypercube parity bipartition (`Tonapi.tex`, Definition at lines 164–170)**:
   Even- and odd-weight vertex parts `hypercubeEvenPart n` and `hypercubeOddPart n`, their
   coordinate-sum parity characterizations (`mem_hypercubeEvenPart_iff_even_sum`,
   `mem_hypercubeOddPart_iff_odd_sum`), disjointness, union, edge bipartiteness
   (`hypercubeGraph_adj_mem_parts`), and explicit `Fin 2`-coloring `hypercubeParityColoring n`.
3. **Repaired hypercube and finite bipartite DCLs (`Tonapi.tex`, Theorem 5.4, and Remark 5.5)**:
   Evolved hypercube labeling `hypercubeDCL n g`, dynamic coprime labeling under any injective
   coprime-preserving transformation (`isDynamicCoprimeLabeling_hypercubeDCL`,
   `exists_isDynamicCoprimeLabeling_hypercubeGraph`), unboundedness under squaring
   (`isUnboundedDCL_hypercubeDCL_powerDCLMap_two`), exact characterization for arbitrary
   coprime-preserving `g` (`exists_isDynamicCoprimeLabeling_hypercubeGraph_iff`), and extension to
   arbitrary finite bipartite graphs (`isDynamicCoprimeLabeling_bipartite`,
   `exists_isDynamicCoprimeLabeling_of_isBipartite`).
4. **Sharpness counterexamples for missing injectivity (`Tonapi.tex`, Erratum 2)**:
   Failure of DCL existence on `hypercubeGraph n` under `fun _ ↦ 1` for `1 ≤ n` (sharp at `n = 0`)
   and under `parityCollapseDCLMap` for `2 ≤ n` (sharp at `n = 1`).
5. **Concrete evolution on $Q_3$ (`Tonapi.tex`, Figure 5)**:
   Explicit parity-separated prime labeling `q3FigureFiveLabeling`, coprimality, unboundedness under
   `powerDCLMap 2`, and exact label tables at `t = 0` and `t = 1`.
-/

public section

namespace Papers.arxiv_2603_22552

open SimpleGraph

/-! ### 1. Non-Injective Coprime-Preserving Maps on `ℕ+` -/

/-- The constant map `fun _ ↦ 1` on `ℕ+` is coprime-preserving (though non-injective). -/
theorem isCoprimePreserving_const_one : IsCoprimePreserving (fun _ ↦ 1) :=
  isCoprimePreserving_iff.mpr fun _ _ _ ↦ PNat.one_coprime

/-- Non-constant non-injective coprime-preserving map on `ℕ+`, sending even positive integers to
`2` and odd positive integers to `1`. -/
@[expose] def parityCollapseDCLMap (x : ℕ+) : ℕ+ := if 2 ∣ (x : ℕ) then 2 else 1

/-- Definitional expansion of `parityCollapseDCLMap`. -/
theorem parityCollapseDCLMap_def (x : ℕ+) :
    parityCollapseDCLMap x = if 2 ∣ (x : ℕ) then 2 else 1 := rfl

@[simp, grind =] theorem parityCollapseDCLMap_one : parityCollapseDCLMap 1 = 1 := by decide

@[simp, grind =] theorem parityCollapseDCLMap_two : parityCollapseDCLMap 2 = 2 := by decide

/-- `parityCollapseDCLMap` is non-constant (`1` and `2` have distinct images). -/
theorem parityCollapseDCLMap_ne_const : parityCollapseDCLMap 1 ≠ parityCollapseDCLMap 2 := by
  decide

/-- `parityCollapseDCLMap` is globally coprime-preserving on `ℕ+`. -/
theorem isCoprimePreserving_parityCollapseDCLMap :
    IsCoprimePreserving parityCollapseDCLMap := by
  rw [isCoprimePreserving_iff]
  intro a b hab
  rw [parityCollapseDCLMap_def, parityCollapseDCLMap_def]
  split_ifs with ha hb
  · exfalso
    have hcop : Nat.Coprime (a : ℕ) (b : ℕ) := PNat.coprime_coe.mpr hab
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, Nat.prime_two, ha, hb⟩ hcop
  · exact PNat.coprime_one
  · exact PNat.one_coprime
  · exact PNat.one_coprime

/-! ### 2. Hypercube Parity Bipartition (`Tonapi.tex:164–170`) -/

section HypercubesAndBipartite

/-- Even-weight part $V_0 = \{x \in \{0, 1\}^n \mid \sum_i x_i \text{ even}\}$ of the $n$-hypercube
`hypercubeGraph n`. -/
def hypercubeEvenPart (n : ℕ) : Set (Fin n → Bool) := {x | hypercubeBitParity n x = 0}

/-- Definitional expansion of `hypercubeEvenPart`. -/
theorem hypercubeEvenPart_def (n : ℕ) :
    hypercubeEvenPart n = {x | hypercubeBitParity n x = 0} := by rfl

@[simp, grind =] theorem mem_hypercubeEvenPart_iff {n : ℕ} {x : Fin n → Bool} :
    x ∈ hypercubeEvenPart n ↔ hypercubeBitParity n x = 0 := Iff.rfl

/-- Odd-weight part $V_1 = \{x \in \{0, 1\}^n \mid \sum_i x_i \text{ odd}\}$ of the $n$-hypercube
`hypercubeGraph n`. -/
def hypercubeOddPart (n : ℕ) : Set (Fin n → Bool) := {x | hypercubeBitParity n x = 1}

/-- Definitional expansion of `hypercubeOddPart`. -/
theorem hypercubeOddPart_def (n : ℕ) :
    hypercubeOddPart n = {x | hypercubeBitParity n x = 1} := by rfl

@[simp, grind =] theorem mem_hypercubeOddPart_iff {n : ℕ} {x : Fin n → Bool} :
    x ∈ hypercubeOddPart n ↔ hypercubeBitParity n x = 1 := Iff.rfl

private lemma card_filter_true_eq_sum_toNat {n : ℕ} (x : Fin n → Bool) :
    (Finset.univ.filter fun j : Fin n ↦ x j = true).card = ∑ i : Fin n, (x i).toNat := by
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases x i <;> rfl

/-- Membership in `hypercubeEvenPart n` is equivalent to even coordinate sum
`Even (∑ i : Fin n, (x i).toNat)` (`Tonapi.tex:167`). -/
theorem mem_hypercubeEvenPart_iff_even_sum {n : ℕ} {x : Fin n → Bool} :
    x ∈ hypercubeEvenPart n ↔ Even (∑ i : Fin n, (x i).toNat) := by
  rw [mem_hypercubeEvenPart_iff, hypercubeBitParity_def, card_filter_true_eq_sum_toNat,
    Nat.even_iff]

/-- Membership in `hypercubeOddPart n` is equivalent to odd coordinate sum
`Odd (∑ i : Fin n, (x i).toNat)` (`Tonapi.tex:168`). -/
theorem mem_hypercubeOddPart_iff_odd_sum {n : ℕ} {x : Fin n → Bool} :
    x ∈ hypercubeOddPart n ↔ Odd (∑ i : Fin n, (x i).toNat) := by
  rw [mem_hypercubeOddPart_iff, hypercubeBitParity_def, card_filter_true_eq_sum_toNat,
    Nat.odd_iff]

/-- `hypercubeEvenPart n` and `hypercubeOddPart n` are disjoint. -/
theorem disjoint_hypercubeEvenPart_hypercubeOddPart (n : ℕ) :
    Disjoint (hypercubeEvenPart n) (hypercubeOddPart n) :=
  Set.disjoint_left.mpr fun _ h0 h1 ↦ by
    rw [mem_hypercubeEvenPart_iff] at h0; rw [mem_hypercubeOddPart_iff] at h1; omega

/-- `hypercubeEvenPart n` and `hypercubeOddPart n` cover all vertices of `Fin n → Bool`. -/
theorem hypercubeEvenPart_union_hypercubeOddPart (n : ℕ) :
    hypercubeEvenPart n ∪ hypercubeOddPart n = Set.univ := by
  ext x
  simp only [Set.mem_union, mem_hypercubeEvenPart_iff, mem_hypercubeOddPart_iff, Set.mem_univ,
    iff_true]
  have hlt : hypercubeBitParity n x < 2 := by
    rw [hypercubeBitParity_def]; exact Nat.mod_lt _ (by decide)
  omega

/-- Every edge of `hypercubeGraph n` connects one vertex in `hypercubeEvenPart n` and one vertex in
`hypercubeOddPart n`. -/
theorem hypercubeGraph_adj_mem_parts {n : ℕ} {x y : Fin n → Bool}
    (hadj : (hypercubeGraph n).Adj x y) :
    (x ∈ hypercubeEvenPart n ∧ y ∈ hypercubeOddPart n) ∨
      (x ∈ hypercubeOddPart n ∧ y ∈ hypercubeEvenPart n) := by
  obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
  simp only [mem_hypercubeEvenPart_iff, mem_hypercubeOddPart_iff, hypercubeBitParity_def]
  cases hxi : x i
  · simp only [Bool.not_false]
    have hins : (Finset.univ.filter fun j : Fin n ↦ Function.update x i true j = true) =
        insert i (Finset.univ.filter fun j : Fin n ↦ x j = true) := by
      ext j; by_cases hji : j = i <;> simp_all
    have hnotmem : i ∉ Finset.univ.filter fun j : Fin n ↦ x j = true := by simp [hxi]
    rw [hins, Finset.card_insert_of_notMem hnotmem]
    omega
  · simp only [Bool.not_true]
    have herase : (Finset.univ.filter fun j : Fin n ↦ Function.update x i false j = true) =
        (Finset.univ.filter fun j : Fin n ↦ x j = true).erase i := by
      ext j; by_cases hji : j = i <;> simp_all
    have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ x j = true := by simp [hxi]
    have hpos : 1 ≤ (Finset.univ.filter fun j : Fin n ↦ x j = true).card :=
      Finset.card_pos.mpr ⟨i, hmem⟩
    rw [herase, Finset.card_erase_of_mem hmem]
    omega

/-- Explicit `Fin 2`-coloring of `hypercubeGraph n` induced by `hypercubeBitParity n`, whose color
classes are `hypercubeEvenPart n` and `hypercubeOddPart n` (witnessing
`SimpleGraph.isBipartite_hypercubeGraph`). -/
@[expose] def hypercubeParityColoring (n : ℕ) : (hypercubeGraph n).Coloring (Fin 2) :=
  Coloring.mk (fun x ↦ ⟨hypercubeBitParity n x, by
    rw [hypercubeBitParity_def]; exact Nat.mod_lt _ (by decide)⟩) fun {x y} hadj hcol ↦ by
    have hval : hypercubeBitParity n x = hypercubeBitParity n y := congrArg Fin.val hcol
    rcases hypercubeGraph_adj_mem_parts hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      simp_all [mem_hypercubeEvenPart_iff, mem_hypercubeOddPart_iff]

@[simp, grind =] theorem coe_hypercubeParityColoring (n : ℕ) (x : Fin n → Bool) :
    (hypercubeParityColoring n x).val = hypercubeBitParity n x := rfl

/-- Color class `0` of `hypercubeParityColoring n` is `hypercubeEvenPart n`. -/
theorem preimage_hypercubeParityColoring_zero (n : ℕ) :
    hypercubeParityColoring n ⁻¹' {0} = hypercubeEvenPart n := by
  ext x; simp [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff]

/-- Color class `1` of `hypercubeParityColoring n` is `hypercubeOddPart n`. -/
theorem preimage_hypercubeParityColoring_one (n : ℕ) :
    hypercubeParityColoring n ⁻¹' {1} = hypercubeOddPart n := by
  ext x; simp [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff]

/-! ### 3. Repaired Hypercube and Bipartite DCLs (`\label{thm:hypercube}`, Remark 5.5) -/

/-- Canonical evolved labeling of `hypercubeGraph n` under a transformation `g : ℕ+ → ℕ+`,
starting from the parity-separated disjoint-prime labeling `hypercubeCoprimeLabeling n`. -/
noncomputable def hypercubeDCL (n : ℕ) (g : ℕ+ → ℕ+) : ℕ → (Fin n → Bool) → ℕ+ :=
  evolveLabeling g (hypercubeCoprimeLabeling n)

/-- Definitional expansion of `hypercubeDCL`. -/
theorem hypercubeDCL_def (n : ℕ) (g : ℕ+ → ℕ+) :
    hypercubeDCL n g = evolveLabeling g (hypercubeCoprimeLabeling n) := by rfl

@[simp, grind =] theorem hypercubeDCL_zero (n : ℕ) (g : ℕ+ → ℕ+) :
    hypercubeDCL n g 0 = hypercubeCoprimeLabeling n := by
  rw [hypercubeDCL_def, evolveLabeling_zero]

@[simp, grind =] theorem hypercubeDCL_succ (n : ℕ) (g : ℕ+ → ℕ+) (t : ℕ) :
    hypercubeDCL n g (t + 1) = g ∘ hypercubeDCL n g t := by
  rw [hypercubeDCL_def, evolveLabeling_succ]

/-- Pointwise evaluation `hypercubeDCL n g t x = g^[t] (hypercubeCoprimeLabeling n x)`. -/
theorem hypercubeDCL_apply (n : ℕ) (g : ℕ+ → ℕ+) (t : ℕ) (x : Fin n → Bool) :
    hypercubeDCL n g t x = g^[t] (hypercubeCoprimeLabeling n x) := by
  rw [hypercubeDCL_def, evolveLabeling_apply]

/-- Under every injective coprime-preserving transformation `g : ℕ+ → ℕ+`, `hypercubeDCL n g` is a
dynamic coprime labeling of `hypercubeGraph n` (`Tonapi.tex`, Theorem 5.4,
repaired with injectivity of `g`). -/
theorem isDynamicCoprimeLabeling_hypercubeDCL (n : ℕ) {g : ℕ+ → ℕ+}
    (hg : IsCoprimePreserving g) (hinj : Function.Injective g) :
    IsDynamicCoprimeLabeling (hypercubeGraph n) g (hypercubeDCL n g) :=
  isDynamicCoprimeLabeling_evolveLabeling (isCoprimeLabeling_hypercubeCoprimeLabeling n) hg hinj

/-- Every $n$-dimensional hypercube `hypercubeGraph n` admits a dynamic coprime labeling under any
injective coprime-preserving transformation `g : ℕ+ → ℕ+` (`Tonapi.tex`, Theorem 5.4). -/
theorem exists_isDynamicCoprimeLabeling_hypercubeGraph (n : ℕ) {g : ℕ+ → ℕ+}
    (hg : IsCoprimePreserving g) (hinj : Function.Injective g) :
    ∃ f, IsDynamicCoprimeLabeling (hypercubeGraph n) g f :=
  ⟨hypercubeDCL n g, isDynamicCoprimeLabeling_hypercubeDCL n hg hinj⟩

/-- Under squaring `powerDCLMap 2`, `hypercubeDCL n (powerDCLMap 2)` is an unbounded dynamic coprime
labeling of `hypercubeGraph n` for every `n : ℕ`. -/
theorem isUnboundedDCL_hypercubeDCL_powerDCLMap_two (n : ℕ) :
    IsUnboundedDCL (hypercubeGraph n) (powerDCLMap 2) (hypercubeDCL n (powerDCLMap 2)) :=
  isUnboundedDCL_evolveLabeling_powerDCLMap (isCoprimeLabeling_hypercubeCoprimeLabeling n) le_rfl
    ⟨fun _ ↦ false, by rw [coe_hypercubeCoprimeLabeling]; exact two_le_coe_nthPrimePNat _⟩

/-- For an arbitrary (not necessarily injective) coprime-preserving map `g : ℕ+ → ℕ+`,
`hypercubeGraph n` admits a dynamic coprime labeling under `g` if and only if there exists a static
coprime labeling `f₀` whose iterates `g^[t] ∘ f₀` remain injective for all `t : ℕ`. -/
theorem exists_isDynamicCoprimeLabeling_hypercubeGraph_iff (n : ℕ) {g : ℕ+ → ℕ+}
    (hg : IsCoprimePreserving g) :
    (∃ f, IsDynamicCoprimeLabeling (hypercubeGraph n) g f) ↔
      ∃ f₀, (hypercubeGraph n).IsCoprimeLabeling f₀ ∧
        ∀ t : ℕ, Function.Injective (g^[t] ∘ f₀) := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f 0, hf.isCoprimeLabeling_zero, fun t ↦ ?_⟩,
    fun ⟨f₀, hf₀, hinj⟩ ↦ ⟨evolveLabeling g f₀,
      isDynamicCoprimeLabeling_evolveLabeling_of_injective_comp hf₀ hg hinj⟩⟩
  have heq : g^[t] ∘ f 0 = f t := by rw [← evolveLabeling_def, ← hf.eq_evolveLabeling]
  exact heq ▸ hf.injective t

/-- On any finite bipartite graph `G`, evolving `bipartiteCoprimeLabeling hbip` under an injective
coprime-preserving transformation `g` yields a dynamic coprime labeling of `G`
(`Tonapi.tex`, Remark 5.5). -/
theorem isDynamicCoprimeLabeling_bipartite {V : Type*} [Finite V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) {g : ℕ+ → ℕ+} (hg : IsCoprimePreserving g)
    (hinj : Function.Injective g) :
    IsDynamicCoprimeLabeling G g (evolveLabeling g (bipartiteCoprimeLabeling hbip)) :=
  isDynamicCoprimeLabeling_evolveLabeling (isCoprimeLabeling_bipartiteCoprimeLabeling hbip) hg hinj

/-- Every finite bipartite graph `G` admits a dynamic coprime labeling under any injective
coprime-preserving transformation `g` (`Tonapi.tex`, Remark 5.5). -/
theorem exists_isDynamicCoprimeLabeling_of_isBipartite {V : Type*} [Finite V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) {g : ℕ+ → ℕ+} (hg : IsCoprimePreserving g)
    (hinj : Function.Injective g) :
    ∃ f, IsDynamicCoprimeLabeling G g f :=
  ⟨evolveLabeling g (bipartiteCoprimeLabeling hbip),
    isDynamicCoprimeLabeling_bipartite hbip hg hinj⟩

/-! ### 4. Counterexamples for Missing Injectivity (`Tonapi.tex`, Erratum 2) -/

/-- No graph on a nontrivial vertex type (`[Nontrivial V]`) admits a dynamic coprime labeling under
the constant coprime-preserving map `fun _ ↦ 1`, since `f 1` collapses all vertices to `1`. -/
theorem not_exists_isDynamicCoprimeLabeling_const_one_of_nontrivial {V : Type*} [Nontrivial V]
    (G : SimpleGraph V) :
    ¬ ∃ f, IsDynamicCoprimeLabeling G (fun _ ↦ 1) f := by
  rintro ⟨f, hf⟩
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hu : f 1 u = 1 := congrFun (hf.step 0) u
  have hv : f 1 v = 1 := congrFun (hf.step 0) v
  exact huv (hf.injective 1 (hu.trans hv.symm))

/-- For `1 ≤ n`, `fun _ ↦ 1` is coprime-preserving yet `hypercubeGraph n` admits no dynamic coprime
labeling under `fun _ ↦ 1`, showing that injectivity of `g` cannot be omitted on `Q_n` (`n ≥ 1`). -/
theorem not_exists_isDynamicCoprimeLabeling_hypercubeGraph_const_one {n : ℕ} (hn : 1 ≤ n) :
    IsCoprimePreserving (fun _ ↦ 1) ∧
      ¬ ∃ f, IsDynamicCoprimeLabeling (hypercubeGraph n) (fun _ ↦ 1) f := by
  have : Nontrivial (Fin n → Bool) :=
    ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h ⟨0, hn⟩)⟩
  exact ⟨isCoprimePreserving_const_one,
    not_exists_isDynamicCoprimeLabeling_const_one_of_nontrivial (hypercubeGraph n)⟩

/-- At `n = 0` (`|V(Q_0)| = 1`), `hypercubeGraph 0` does admit a dynamic coprime labeling under
`fun _ ↦ 1`, witnessing sharpness of `1 ≤ n`. -/
theorem isDynamicCoprimeLabeling_hypercubeDCL_zero_const_one :
    IsDynamicCoprimeLabeling (hypercubeGraph 0) (fun _ ↦ 1) (hypercubeDCL 0 (fun _ ↦ 1)) :=
  isDynamicCoprimeLabeling_evolveLabeling_of_injective_comp
    (isCoprimeLabeling_hypercubeCoprimeLabeling 0)
    isCoprimePreserving_const_one fun _ ↦ Function.injective_of_subsingleton _

/-- For `2 ≤ n`, the non-constant coprime-preserving map `parityCollapseDCLMap` admits no dynamic
coprime labeling on `hypercubeGraph n`, since `|V(Q_n)| = 2^n ≥ 4 > 2 = |{1, 2}|`. -/
theorem not_exists_isDynamicCoprimeLabeling_hypercubeGraph_parityCollapse {n : ℕ} (hn : 2 ≤ n) :
    IsCoprimePreserving parityCollapseDCLMap ∧
      ¬ ∃ f, IsDynamicCoprimeLabeling (hypercubeGraph n) parityCollapseDCLMap f := by
  refine ⟨isCoprimePreserving_parityCollapseDCLMap, ?_⟩
  rintro ⟨f, hf⟩
  let v₀ : Fin n → Bool := fun _ ↦ false
  let v₁ : Fin n → Bool := Function.update (fun _ ↦ false) ⟨0, by omega⟩ true
  let v₂ : Fin n → Bool := Function.update (fun _ ↦ false) ⟨1, hn⟩ true
  have h01 : v₀ ≠ v₁ := fun h ↦ by have := congrFun h ⟨0, by omega⟩; simp [v₀, v₁] at this
  have h02 : v₀ ≠ v₂ := fun h ↦ by have := congrFun h ⟨1, hn⟩; simp [v₀, v₂] at this
  have h12 : v₁ ≠ v₂ := fun h ↦ by have := congrFun h ⟨1, hn⟩; simp [v₁, v₂] at this
  have htwo : ∀ v : Fin n → Bool, f 1 v = 1 ∨ f 1 v = 2 := fun v ↦ by
    have hstep := congrFun (hf.step 0) v
    rw [Function.comp_apply, parityCollapseDCLMap_def] at hstep
    split_ifs at hstep
    · exact Or.inr hstep
    · exact Or.inl hstep
  rcases htwo v₀ with hv₀ | hv₀ <;> rcases htwo v₁ with hv₁ | hv₁ <;>
    rcases htwo v₂ with hv₂ | hv₂
  · exact h01 (hf.injective 1 (hv₀.trans hv₁.symm))
  · exact h01 (hf.injective 1 (hv₀.trans hv₁.symm))
  · exact h02 (hf.injective 1 (hv₀.trans hv₂.symm))
  · exact h12 (hf.injective 1 (hv₁.trans hv₂.symm))
  · exact h12 (hf.injective 1 (hv₁.trans hv₂.symm))
  · exact h02 (hf.injective 1 (hv₀.trans hv₂.symm))
  · exact h01 (hf.injective 1 (hv₀.trans hv₁.symm))
  · exact h01 (hf.injective 1 (hv₀.trans hv₁.symm))

/-- At `n = 1` (`|V(Q_1)| = 2`), `hypercubeGraph 1` admits a stationary dynamic coprime labeling
under `parityCollapseDCLMap` assigning `false ↦ 1` and `true ↦ 2`, witnessing sharpness of
`2 ≤ n`. -/
theorem exists_isDynamicCoprimeLabeling_hypercubeGraph_one_parityCollapse :
    ∃ f, IsDynamicCoprimeLabeling (hypercubeGraph 1) parityCollapseDCLMap f := by
  let f₀ : (Fin 1 → Bool) → ℕ+ := fun x ↦ if x 0 then 2 else 1
  have hf₀ : (hypercubeGraph 1).IsCoprimeLabeling f₀ := by
    refine isCoprimeLabeling_iff.mpr ⟨fun x y hxy ↦ funext fun i ↦ ?_, fun x y hadj ↦ ?_⟩
    · fin_cases i; dsimp only
      cases hx : x 0 <;> cases hy : y 0
      · exact hx.trans hy.symm
      · exfalso; simp [f₀, hx, hy] at hxy
      · exfalso; simp [f₀, hx, hy] at hxy
      · exact hx.trans hy.symm
    · dsimp only [f₀]
      split_ifs with hx hy
      · exfalso
        have hxy : x = y := funext fun i ↦ by fin_cases i; exact hx.trans hy.symm
        exact (hypercubeGraph 1).ne_of_adj hadj hxy
      · exact PNat.coprime_one
      · exact PNat.one_coprime
      · exact PNat.one_coprime
  have hfix : ∀ t : ℕ, parityCollapseDCLMap^[t] ∘ f₀ = f₀ := by
    intro t; induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ', Function.comp_assoc, ih]
      funext x; dsimp only [Function.comp_apply, f₀]; cases x 0 <;> simp
  exact ⟨evolveLabeling parityCollapseDCLMap f₀,
    isDynamicCoprimeLabeling_evolveLabeling_of_injective_comp hf₀
      isCoprimePreserving_parityCollapseDCLMap fun t ↦ (hfix t).symm ▸ hf₀.injective⟩

/-! ### 5. Concrete Evolution on $Q_3$ (`Tonapi.tex`, Figure 5) -/

/-- Explicit parity-separated prime labeling of $Q_3$ (`hypercubeGraph 3`), assigning
`000 ↦ 2, 011 ↦ 3, 101 ↦ 5, 110 ↦ 7` on `hypercubeEvenPart 3` and
`001 ↦ 11, 010 ↦ 13, 100 ↦ 17, 111 ↦ 19` on `hypercubeOddPart 3` (`Tonapi.tex`, Figure 5). -/
@[expose] def q3FigureFiveLabeling (x : Fin 3 → Bool) : ℕ+ :=
  match x 0, x 1, x 2 with
  | false, false, false => 2 | false, true, true => 3
  | true, false, true => 5 | true, true, false => 7
  | false, false, true => 11 | false, true, false => 13
  | true, false, false => 17 | true, true, true => 19

/-- Definitional expansion of `q3FigureFiveLabeling`. -/
theorem q3FigureFiveLabeling_def (x : Fin 3 → Bool) :
    q3FigureFiveLabeling x =
      match x 0, x 1, x 2 with
      | false, false, false => 2 | false, true, true => 3
      | true, false, true => 5 | true, true, false => 7
      | false, false, true => 11 | false, true, false => 13
      | true, false, false => 17 | true, true, true => 19 := rfl

private def q3FigureFiveDecode : ℕ → Fin 3 → Bool
  | 2 => ![false, false, false] | 3 => ![false, true, true]
  | 5 => ![true, false, true] | 7 => ![true, true, false]
  | 11 => ![false, false, true] | 13 => ![false, true, false]
  | 17 => ![true, false, false] | _ => ![true, true, true]

private lemma q3FigureFiveDecode_leftInverse :
    Function.LeftInverse (fun y : ℕ+ ↦ q3FigureFiveDecode (y : ℕ)) q3FigureFiveLabeling := by
  intro x; funext i
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> fin_cases i <;>
    simp [q3FigureFiveLabeling_def, q3FigureFiveDecode, h0, h1, h2]

private lemma prime_coe_q3FigureFiveLabeling (x : Fin 3 → Bool) :
    (q3FigureFiveLabeling x : ℕ).Prime := by
  rw [q3FigureFiveLabeling_def]; cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

/-- `q3FigureFiveLabeling` is a static coprime labeling of `hypercubeGraph 3`. -/
theorem isCoprimeLabeling_q3FigureFiveLabeling :
    (hypercubeGraph 3).IsCoprimeLabeling q3FigureFiveLabeling := by
  have hinj : Function.Injective q3FigureFiveLabeling := q3FigureFiveDecode_leftInverse.injective
  refine isCoprimeLabeling_iff.mpr ⟨hinj, fun x y hadj ↦ ?_⟩
  rw [← PNat.coprime_coe]
  exact (Nat.coprime_primes (prime_coe_q3FigureFiveLabeling x)
    (prime_coe_q3FigureFiveLabeling y)).mpr
    (PNat.coe_injective.ne (hinj.ne ((hypercubeGraph 3).ne_of_adj hadj)))

/-- Evolving `q3FigureFiveLabeling` under squaring `powerDCLMap 2` yields an unbounded dynamic
coprime labeling of `hypercubeGraph 3` (`Tonapi.tex`, Figure 5). -/
theorem isUnboundedDCL_q3FigureFiveLabeling :
    IsUnboundedDCL (hypercubeGraph 3) (powerDCLMap 2)
      (evolveLabeling (powerDCLMap 2) q3FigureFiveLabeling) :=
  isUnboundedDCL_evolveLabeling_powerDCLMap isCoprimeLabeling_q3FigureFiveLabeling le_rfl
    ⟨![false, false, false], by decide⟩

/-- Initial labels at `t = 0` on all eight vertices of $Q_3$ under `q3FigureFiveLabeling`
(`Tonapi.tex`, Figure 5). -/
theorem q3FigureFive_evolve_zero_values :
    let f := evolveLabeling (powerDCLMap 2) q3FigureFiveLabeling
    f 0 ![false, false, false] = 2 ∧ f 0 ![false, true, true] = 3 ∧
      f 0 ![true, false, true] = 5 ∧ f 0 ![true, true, false] = 7 ∧
      f 0 ![false, false, true] = 11 ∧ f 0 ![false, true, false] = 13 ∧
      f 0 ![true, false, false] = 17 ∧ f 0 ![true, true, true] = 19 := by decide

/-- Squared labels at `t = 1` on all eight vertices of $Q_3$ under `powerDCLMap 2`:
`4, 9, 25, 49, 121, 169, 289, 361` (`Tonapi.tex`, Figure 5). -/
theorem q3FigureFive_evolve_one_values :
    let f := evolveLabeling (powerDCLMap 2) q3FigureFiveLabeling
    f 1 ![false, false, false] = 4 ∧ f 1 ![false, true, true] = 9 ∧
      f 1 ![true, false, true] = 25 ∧ f 1 ![true, true, false] = 49 ∧
      f 1 ![false, false, true] = 121 ∧ f 1 ![false, true, false] = 169 ∧
      f 1 ![true, false, false] = 289 ∧ f 1 ![true, true, true] = 361 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [evolveLabeling_apply, powerDCLMap_iterate]; decide)

end HypercubesAndBipartite

end Papers.arxiv_2603_22552
