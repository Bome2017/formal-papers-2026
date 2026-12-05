module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur F. Ramos, David Barros Hulak, Ruy J.
   G. B. de Queiroz, "Pair-Trace Absorption Certificates for Regular Induced Subgraphs",
   arXiv:2604.23882, https://arxiv.org/abs/2604.23882. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23882.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Terminal Modular Criterion, Parity Base, and Conditional Dyadic Threshold

This module formalizes Sections 2, 3, 4, and 7 of Ramos, Hulak, and de Queiroz,
*Pair-Trace Absorption Certificates for Regular Induced Subgraphs* (`arXiv:2604.23882`), under
standard Lean axioms:

- **Lemma 2.1** (`lem:terminal`): `terminal_modular_criterion` — any `q`-modular witness of size at
  most `q` induces a regular subgraph.
- **Lemma 3.1** (`lem:parity`): `parity_partition`, `parity_partition_div_two`, and
  `exists_twoModular_card_ge_half` — every finite graph on `n` vertices contains an induced
  subgraph on at least `n / 2` vertices whose degrees are all even, proved via the modulo-2 graph
  Laplacian.
- **Theorem 4.1** (`thm:conditional-threshold`): `FirstBitLiftProperty`, `HigherBitLiftProperty`,
  and `conditional_dyadic_threshold` — polynomial-loss exact-size dyadic lifting implies
  `M(2^r, 2^r) ≤ 2^(A (r + 1)^2)` and `F(n) / log n → ∞`.
- **Conjectures 7.1–7.3** (`conj:polynomial-lifting`, `conj:first-bit`, `conj:higher-bit`):
  `PolynomialDyadicLiftingConjecture`, `FirstBitObstructionConjecture`,
  `HigherBitAffineObstructionConjecture`, `polynomialDyadicLifting_implies_superlog`, and
  `polynomialDyadicLifting_iff_conj_parts`.
-/

namespace Papers.arxiv_2604_23882

public section

variable {V : Type*}

/-! ### Terminal modular criterion (§2) -/

/-- Terminal modular criterion: if a vertex subset `U` is `q`-modular and has cardinality at most
`q`, then the induced subgraph `G[U]` is regular. -/
theorem terminal_modular_criterion {G : SimpleGraph V} {q : ℕ} {U : Finset V}
    (hmod : IsModular G q U) (hcard : U.card ≤ q) :
    IsRegularInduced G U := by
  rw [isModular_iff] at hmod
  by_cases hU : U.Nonempty
  · rcases hU with ⟨u₀, hu₀⟩
    rw [isRegularInduced_iff]
    refine ⟨inducedDeg G U u₀, fun v hv => ?_⟩
    have hcongr : inducedDeg G U v ≡ inducedDeg G U u₀ [MOD q] := hmod v hv u₀ hu₀
    have hv_lt : inducedDeg G U v < q := lt_of_lt_of_le (inducedDeg_lt_card G hv) hcard
    have hu_lt : inducedDeg G U u₀ < q := lt_of_lt_of_le (inducedDeg_lt_card G hu₀) hcard
    have hmod_eq : inducedDeg G U v % q = inducedDeg G U u₀ % q := hcongr
    rwa [Nat.mod_eq_of_lt hv_lt, Nat.mod_eq_of_lt hu_lt] at hmod_eq
  · rw [Finset.not_nonempty_iff_eq_empty] at hU
    subst hU
    exact isRegularInduced_empty G

/-! ### Parity partition via the modulo-2 Laplacian (§3) -/

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

private lemma zmod2_eq_ite_add (a b : ZMod 2) :
    (if a = b then (1 : ZMod 2) else 0) = 1 + a + b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_sum_symm_diag_zero_fin {n : ℕ} (f : Fin n → Fin n → ZMod 2)
    (hdiag : ∀ i, f i i = 0) (hsymm : ∀ i j, f i j = f j i) :
    ∑ i : Fin n, ∑ j : Fin n, f i j = 0 := by
  rw [← Fintype.sum_prod_type']
  let Slt : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  let Sgt : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.2 < p.1)
  let Seq : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 = p.2)
  have hunion : (Finset.univ : Finset (Fin n × Fin n)) = Slt ∪ Sgt ∪ Seq := by
    ext ⟨i, j⟩
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, Slt, Sgt, Seq,
      true_iff]
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hdisj1 : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
  have hdisj2 : Disjoint (Slt ∪ Sgt) Seq := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have heq : p.1 = p.2 := (Finset.mem_filter.mp hp2).2
    rcases Finset.mem_union.mp hp1 with h1 | h2
    · exact (ne_of_lt (Finset.mem_filter.mp h1).2) heq
    · exact (ne_of_gt (Finset.mem_filter.mp h2).2) heq
  rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hSeq : ∑ p ∈ Seq, f p.1 p.2 = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
    rw [heq, hdiag]
  have hSgt : ∑ p ∈ Sgt, f p.1 p.2 = ∑ p ∈ Slt, f p.1 p.2 := by
    refine Finset.sum_bij (fun p _ => Prod.swap p) ?_ ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨Prod.swap p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hp).2⟩, Prod.swap_swap p⟩
    · intro p _
      exact hsymm p.1 p.2
  rw [hSeq, add_zero, hSgt, zmod2_add_self]

private lemma zmod2_sum_symm_diag_zero [Fintype V] (f : V → V → ZMod 2)
    (hdiag : ∀ v, f v v = 0) (hsymm : ∀ v w, f v w = f w v) :
    ∑ v : V, ∑ w : V, f v w = 0 := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  rw [← e.sum_comp]
  simp_rw [← e.sum_comp]
  exact zmod2_sum_symm_diag_zero_fin (fun i j => f (e i) (e j))
    (fun i => hdiag (e i)) (fun i j => hsymm (e i) (e j))

private lemma zmod2_linearMap_eq_dotProduct [Fintype V]
    (ψ : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ∃ x : V → ZMod 2, ∀ y : V → ZMod 2, ψ y = dotProduct x y := by
  classical
  refine ⟨fun v => ψ (Pi.single v 1), fun y => ?_⟩
  have hy : y = ∑ v : V, y v • Pi.single v (1 : ZMod 2) := by
    ext w
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy]
  rw [map_sum]
  simp only [LinearMap.map_smul, smul_eq_mul, dotProduct]
  refine Finset.sum_congr rfl fun v _ => mul_comm _ _

private lemma exists_symm_mulVec_eq [Fintype V]
    (L : Matrix V V (ZMod 2)) (hsymm : L.IsSymm) (d : V → ZMod 2)
    (horth : ∀ x : V → ZMod 2, L.mulVec x = 0 → dotProduct x d = 0) :
    ∃ c : V → ZMod 2, L.mulVec c = d := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hnot
  have hd_not : d ∉ LinearMap.range L.mulVecLin := by
    rintro ⟨c, hc⟩
    exact hnot ⟨c, by simpa [Matrix.mulVecLin_apply] using hc⟩
  rcases Submodule.exists_le_ker_of_notMem hd_not with ⟨ψ, hψd, hle⟩
  rcases zmod2_linearMap_eq_dotProduct ψ with ⟨x, hx⟩
  have hLx : L.mulVec x = 0 := by
    ext v
    have hmem : L.mulVec (Pi.single v 1) ∈ LinearMap.range L.mulVecLin :=
      ⟨Pi.single v 1, Matrix.mulVecLin_apply L _⟩
    have hzero : ψ (L.mulVec (Pi.single v 1)) = 0 := hle hmem
    rw [hx] at hzero
    have hdot : dotProduct x (L.mulVec (Pi.single v 1)) = (L.mulVec x) v := by
      have hsym : L.transpose = L := hsymm
      calc dotProduct x (L.mulVec (Pi.single v 1))
          = dotProduct (Matrix.vecMul x L) (Pi.single v 1) :=
              Matrix.dotProduct_mulVec x L (Pi.single v 1)
        _ = dotProduct (L.transpose.mulVec x) (Pi.single v 1) := by rw [Matrix.mulVec_transpose]
        _ = dotProduct (L.mulVec x) (Pi.single v 1) := by rw [hsym]
        _ = (L.mulVec x) v := by simp [dotProduct, Pi.single_apply]
    rw [← hdot]
    exact hzero
  have hxd : dotProduct x d = 0 := horth x hLx
  exact hψd (by rw [hx, hxd])

/-- Parity partition: every finite simple graph on `n` vertices contains an induced subgraph on at
least `n / 2` vertices in which all induced degrees are even. -/
theorem parity_partition [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, Fintype.card V ≤ 2 * S.card ∧ ∀ v ∈ S, Even (inducedDeg G S v) := by
  classical
  let d : V → ZMod 2 := fun v => (G.degree v : ZMod 2)
  let L : Matrix V V (ZMod 2) := fun v w =>
    if v = w then d v else if G.Adj v w then 1 else 0
  have hsymm : L.IsSymm := by
    ext v w
    rw [Matrix.transpose_apply]
    dsimp only [L]
    by_cases hvw : v = w
    · subst hvw; simp
    · have hwv : w ≠ v := Ne.symm hvw
      simp [hvw, hwv, G.adj_comm]
  have hquad : ∀ x : V → ZMod 2, dotProduct x (L.mulVec x) = dotProduct x d := by
    intro x
    have hexpand : dotProduct x (L.mulVec x) = ∑ v : V, ∑ w : V, x v * (L v w * x w) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hexpand]
    let f : V → V → ZMod 2 := fun v w => if v = w then 0 else x v * (L v w * x w)
    have hsplit : ∀ v : V,
        ∑ w : V, x v * (L v w * x w) = x v * d v + ∑ w : V, f v w := by
      intro v
      have hterm : ∀ w : V,
          x v * (L v w * x w) = (if v = w then x v * d v else 0) + f v w := by
        intro w
        by_cases hvw : v = w
        · subst hvw
          simp only [f, L, ↓reduceIte, add_zero]
          calc x v * (d v * x v) = (x v * x v) * d v := by ring
            _ = x v * d v := by rw [zmod2_mul_self]
        · simp [f, hvw]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hoff : ∑ v : V, ∑ w : V, f v w = 0 := by
      refine zmod2_sum_symm_diag_zero f (fun v => by simp [f]) (fun v w => ?_)
      by_cases hvw : v = w
      · subst hvw; simp [f]
      · have hwv : w ≠ v := Ne.symm hvw
        have hLvw : L v w = L w v := by
          have h := congrFun (congrFun hsymm v) w
          simpa [Matrix.transpose_apply] using h.symm
        simp only [f, hvw, hwv, ↓reduceIte]
        rw [hLvw]
        ring
    rw [hoff, add_zero]
    rfl
  have horth : ∀ x : V → ZMod 2, L.mulVec x = 0 → dotProduct x d = 0 := by
    intro x hx
    rw [← hquad x, hx, dotProduct_zero]
  rcases exists_symm_mulVec_eq L hsymm d horth with ⟨c, hc⟩
  have heven_class : ∀ a : ZMod 2,
      let S := Finset.univ.filter (fun v : V => c v = a)
      ∀ v ∈ S, Even (inducedDeg G S v) := by
    intro a S v hv
    have hcv : c v = a := (Finset.mem_filter.mp hv).2
    have hdeg_zmod : (inducedDeg G S v : ZMod 2) = 0 := by
      rw [inducedDeg_eq_card_filter]
      have hfilt : S.filter (G.Adj v) =
          (G.neighborFinset v).filter (fun u => c u = c v) := by
        ext u
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.mem_neighborFinset, hcv]
        exact and_comm
      rw [hfilt, Finset.card_filter, Nat.cast_sum]
      have hcast : ∀ u : V, ((if c u = c v then 1 else 0 : ℕ) : ZMod 2) = 1 + c u + c v := by
        intro u
        rw [← zmod2_eq_ite_add (c u) (c v)]
        split_ifs <;> simp
      simp_rw [hcast, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hLcv : (L.mulVec c) v = d v * c v + ∑ u ∈ G.neighborFinset v, c u := by
        simp only [Matrix.mulVec, dotProduct]
        have hterm : ∀ u : V, L v u * c u =
            (if v = u then d v * c v else 0) + (if G.Adj v u then c u else 0) := by
          intro u
          by_cases hvu : v = u
          · subst hvu
            simp [L]
          · simp only [L, hvu, ↓reduceIte, zero_add]
            split_ifs <;> simp
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 1
        · simp
        · rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext u
          simp [SimpleGraph.mem_neighborFinset]
      have hcard_eq : (G.neighborFinset v).card = G.degree v := rfl
      rw [hcard_eq]
      have hcv_eq : (L.mulVec c) v = d v := congrFun hc v
      calc (G.degree v : ZMod 2) + ∑ u ∈ G.neighborFinset v, c u +
              (G.degree v : ZMod 2) * c v
          = d v + (d v * c v + ∑ u ∈ G.neighborFinset v, c u) := by
              change d v + ∑ u ∈ G.neighborFinset v, c u + d v * c v = _
              ring
        _ = d v + (L.mulVec c) v := by rw [← hLcv]
        _ = d v + d v := by rw [hcv_eq]
        _ = 0 := zmod2_add_self (d v)
    rw [ZMod.natCast_eq_zero_iff] at hdeg_zmod
    exact even_iff_two_dvd.mpr hdeg_zmod
  let V0 : Finset V := Finset.univ.filter (fun v : V => c v = 0)
  let V1 : Finset V := Finset.univ.filter (fun v : V => c v = 1)
  have hdisj : Disjoint V0 V1 := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    have h0 : c v = 0 := (Finset.mem_filter.mp hv0).2
    have h1 : c v = 1 := (Finset.mem_filter.mp hv1).2
    exact zero_ne_one (h0.symm.trans h1)
  have hunion : V0 ∪ V1 = Finset.univ := by
    ext v
    simp only [V0, V1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact zmod2_eq_zero_or_one (c v)
  have hsum_card : V0.card + V1.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  by_cases hle : V1.card ≤ V0.card
  · exact ⟨V0, by omega, heven_class 0⟩
  · exact ⟨V1, by omega, heven_class 1⟩

/-- Real-valued form of the parity partition lower bound: at least `|V| / 2` vertices induce an
even-degree subgraph. -/
theorem parity_partition_div_two [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, (Fintype.card V : ℝ) / 2 ≤ (S.card : ℝ) ∧
      ∀ v ∈ S, Even (inducedDeg G S v) := by
  rcases parity_partition G with ⟨S, hcard, heven⟩
  refine ⟨S, ?_, heven⟩
  have hcard' : (Fintype.card V : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hcard
  linarith

/-- Parity partition corollary in modular-witness form: every finite simple graph contains a
`2`-modular witness of size at least half the vertex count. -/
theorem exists_twoModular_card_ge_half [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, IsModular G 2 S ∧ Fintype.card V ≤ 2 * S.card := by
  rcases parity_partition G with ⟨S, hcard, heven⟩
  refine ⟨S, ?_, hcard⟩
  rw [isModular_iff]
  intro u hu v hv
  have hu2 : inducedDeg G S u % 2 = 0 := Nat.mod_eq_zero_of_dvd (even_iff_two_dvd.mp (heven u hu))
  have hv2 : inducedDeg G S v % 2 = 0 := Nat.mod_eq_zero_of_dvd (even_iff_two_dvd.mp (heven v hv))
  exact hu2.trans hv2.symm

/-! ### Conditional dyadic threshold theorem (§4) -/

/-- First-bit lifting hypothesis: every `2`-modular witness of size at least `C₀ * m` contains a
`4`-modular witness of exact size `m`. -/
def FirstBitLiftProperty (C₀ : ℝ) : Prop :=
  0 < C₀ ∧
    ∀ (m : ℕ), 1 ≤ m → ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)),
      IsModular G 2 A → C₀ * (m : ℝ) ≤ (A.card : ℝ) →
        ∃ W ⊆ A, IsModular G 4 W ∧ W.card = m

lemma firstBitLiftProperty_def (C₀ : ℝ) :
    FirstBitLiftProperty C₀ =
      (0 < C₀ ∧
        ∀ (m : ℕ), 1 ≤ m → ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)),
          IsModular G 2 A → C₀ * (m : ℝ) ≤ (A.card : ℝ) →
            ∃ W ⊆ A, IsModular G 4 W ∧ W.card = m) := by
  rfl

/-- Higher-bit lifting hypothesis: for every power of two `q = 2^j ≥ 4`, every `q`-modular witness
of size at least `C * q^a * m` contains a `2q`-modular witness of exact size `m`. -/
def HigherBitLiftProperty (C a : ℝ) : Prop :=
  0 < C ∧ 0 < a ∧
    ∀ (j : ℕ), 2 ≤ j → ∀ (m : ℕ), 1 ≤ m →
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)),
        IsModular G (2 ^ j) A → C * ((2 ^ j : ℕ) : ℝ) ^ a * (m : ℝ) ≤ (A.card : ℝ) →
          ∃ W ⊆ A, IsModular G (2 ^ (j + 1)) W ∧ W.card = m

lemma higherBitLiftProperty_def (C a : ℝ) :
    HigherBitLiftProperty C a =
      (0 < C ∧ 0 < a ∧
        ∀ (j : ℕ), 2 ≤ j → ∀ (m : ℕ), 1 ≤ m →
          ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)),
            IsModular G (2 ^ j) A → C * ((2 ^ j : ℕ) : ℝ) ^ a * (m : ℝ) ≤ (A.card : ℝ) →
              ∃ W ⊆ A, IsModular G (2 ^ (j + 1)) W ∧ W.card = m) := by
  rfl

private lemma isRegularInduced_pair [DecidableEq V] {G : SimpleGraph V} {u v : V} (huv : u ≠ v) :
    IsRegularInduced G ({u, v} : Finset V) := by
  classical
  rw [isRegularInduced_iff]
  by_cases hadj : G.Adj u v
  · refine ⟨1, fun w hw => ?_⟩
    rw [inducedDeg_eq_card_filter]
    rcases Finset.mem_insert.mp hw with hwu | hwv
    · rw [hwu]
      have hfilt : ({u, v} : Finset V).filter (G.Adj u) = {v} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, h⟩
          · exact absurd h (G.loopless.irrefl _)
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, hadj⟩
      rw [hfilt, Finset.card_singleton]
    · rw [Finset.mem_singleton.mp hwv]
      have hfilt : ({u, v} : Finset V).filter (G.Adj v) = {u} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, h⟩
          · rfl
          · exact absurd h (G.loopless.irrefl _)
        · rintro rfl
          exact ⟨Or.inl rfl, hadj.symm⟩
      rw [hfilt, Finset.card_singleton]
  · refine ⟨0, fun w hw => ?_⟩
    rw [inducedDeg_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hwx
    rcases Finset.mem_insert.mp hw with hwu | hwv
    · rw [hwu] at hwx
      rcases Finset.mem_insert.mp hx with hxu | hxv
      · rw [hxu] at hwx
        exact G.loopless.irrefl u hwx
      · rw [Finset.mem_singleton.mp hxv] at hwx
        exact hadj hwx
    · rw [Finset.mem_singleton.mp hwv] at hwx
      rcases Finset.mem_insert.mp hx with hxu | hxv
      · rw [hxu] at hwx
        exact hadj hwx.symm
      · rw [Finset.mem_singleton.mp hxv] at hwx
        exact G.loopless.irrefl v hwx

private lemma modularWitnessThreshold_two_two_le : modularWitnessThreshold 2 2 ≤ 2 := by
  refine modularWitnessThreshold_le ?_
  rw [modularWitnessProperty_def]
  intro n hn G
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := by simp [u, v, Fin.ext_iff]
  refine ⟨{u, v}, isModular_of_isRegularInduced (isRegularInduced_pair huv), ?_⟩
  exact Finset.card_pair huv

private lemma exists_two_pow_ge (x : ℝ) : ∃ k : ℕ, x ≤ (2 : ℝ) ^ k := by
  refine ⟨Nat.ceil (max x 0), ?_⟩
  have h1 : x ≤ (Nat.ceil (max x 0) : ℝ) := le_trans (le_max_left x 0) (Nat.le_ceil _)
  have h2 : (Nat.ceil (max x 0) : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (max x 0)) := by
    exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := Nat.ceil (max x 0)))
  exact le_trans h1 h2

private lemma cube_le_two_pow : ∀ r : ℕ, 10 ≤ r → r ^ 3 ≤ 2 ^ r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h7 : 7 * k ^ 2 ≤ k ^ 3 := by
      have : 7 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right (k ^ 2) (by omega)
      linarith
    have h1 : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by nlinarith
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

private lemma dyadic_ladder_step {C a : ℝ} (h2 : HigherBitLiftProperty C a)
    {kC ka : ℕ} (hkC : C ≤ (2 : ℝ) ^ kC) (hka : a ≤ (ka : ℝ))
    {r : ℕ} (hr : 2 ≤ r) :
    ∀ d : ℕ, ∀ j : ℕ, 2 ≤ j → j + d = r →
      let e := r + ∑ i ∈ Finset.Ico j r, (kC + ka * i)
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)),
        IsModular G (2 ^ j) A → A.card = 2 ^ e →
          ∃ W ⊆ A, IsModular G (2 ^ r) W ∧ W.card = 2 ^ r := by
  intro d
  induction d with
  | zero =>
    intro j _ hjr e n G A hmod hcard
    have hjr' : j = r := by omega
    subst hjr'
    have he : e = j := by simp [e]
    rw [he] at hcard
    exact ⟨A, Finset.Subset.rfl, hmod, hcard⟩
  | succ d ih =>
    intro j hj hjd e n G A hmod hcard
    have hjr : j < r := by omega
    let e' := r + ∑ i ∈ Finset.Ico (j + 1) r, (kC + ka * i)
    have he_eq : e = (kC + ka * j) + e' := by
      have hico : Finset.Ico j r = insert j (Finset.Ico (j + 1) r) :=
        (Finset.insert_Ico_add_one_left_eq_Ico hjr).symm
      have hnotmem : j ∉ Finset.Ico (j + 1) r := by simp
      dsimp only [e, e']
      rw [hico, Finset.sum_insert hnotmem]
      ring
    have hpow_eq : (2 : ℕ) ^ e = 2 ^ (kC + ka * j) * 2 ^ e' := by
      rw [he_eq, pow_add]
    have hcard_ge : C * ((2 ^ j : ℕ) : ℝ) ^ a * ((2 ^ e' : ℕ) : ℝ) ≤ (A.card : ℝ) := by
      have h2j_ge : (1 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_two_pow
      have hpow_le : ((2 ^ j : ℕ) : ℝ) ^ a ≤ ((2 ^ (ka * j) : ℕ) : ℝ) := by
        calc ((2 ^ j : ℕ) : ℝ) ^ a
            ≤ ((2 ^ j : ℕ) : ℝ) ^ (ka : ℝ) := Real.rpow_le_rpow_of_exponent_le h2j_ge hka
          _ = ((2 ^ j : ℕ) : ℝ) ^ ka := Real.rpow_natCast _ ka
          _ = ((2 ^ (ka * j) : ℕ) : ℝ) := by
              rw [← Nat.cast_pow, ← pow_mul, mul_comm]
      have hC_nonneg : (0 : ℝ) ≤ C := le_of_lt h2.1
      have hm_nonneg : (0 : ℝ) ≤ ((2 ^ e' : ℕ) : ℝ) := by positivity
      calc C * ((2 ^ j : ℕ) : ℝ) ^ a * ((2 ^ e' : ℕ) : ℝ)
          ≤ ((2 : ℝ) ^ kC) * ((2 ^ (ka * j) : ℕ) : ℝ) * ((2 ^ e' : ℕ) : ℝ) := by
            gcongr
        _ = ((2 ^ (kC + ka * j) * 2 ^ e' : ℕ) : ℝ) := by
            have hcast : ((2 : ℝ) ^ kC) = ((2 ^ kC : ℕ) : ℝ) := by norm_cast
            rw [hcast, ← Nat.cast_mul, ← pow_add, ← Nat.cast_mul]
        _ = ((2 ^ e : ℕ) : ℝ) := by rw [← hpow_eq]
        _ = (A.card : ℝ) := by rw [hcard]
    have hm_pos : 1 ≤ 2 ^ e' := Nat.one_le_two_pow
    rcases h2.2.2 j hj (2 ^ e') hm_pos G A hmod hcard_ge with ⟨W', hW'A, hW'mod, hW'card⟩
    rcases ih (j + 1) (by omega) (by omega) G W' hW'mod hW'card with ⟨W, hWW', hWmod, hWcard⟩
    exact ⟨W, hWW'.trans hW'A, hWmod, hWcard⟩

/-- Quadratic-exponent bound on the modular-witness threshold `M(2^r, 2^r)` under polynomial
dyadic lifting hypotheses. -/
theorem conditional_dyadic_threshold_bound {C a C₀ : ℝ}
    (h1 : FirstBitLiftProperty C₀) (h2 : HigherBitLiftProperty C a) :
    ∃ A : ℕ, 0 < A ∧ ∀ r : ℕ, 1 ≤ r →
      modularWitnessThreshold (2 ^ r) (2 ^ r) ≤ 2 ^ (A * (r + 1) ^ 2) := by
  rcases exists_two_pow_ge C₀ with ⟨k₀, hk₀⟩
  rcases exists_two_pow_ge C with ⟨kC, hkC⟩
  let ka : ℕ := Nat.ceil a
  have hka : a ≤ (ka : ℝ) := Nat.le_ceil a
  let A : ℕ := 2 + k₀ + kC + ka
  refine ⟨A, by omega, fun r hr => ?_⟩
  by_cases hr1 : r = 1
  · subst hr1
    have h2le : modularWitnessThreshold 2 2 ≤ 2 := modularWitnessThreshold_two_two_le
    have hA1 : 1 ≤ A * (1 + 1) ^ 2 := by
      dsimp only [A]
      omega
    have hpow : 2 ≤ 2 ^ (A * (1 + 1) ^ 2) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (A * (1 + 1) ^ 2) := Nat.pow_le_pow_right (by omega) hA1
    simpa using le_trans h2le hpow
  · have hr2 : 2 ≤ r := by omega
    let e2 : ℕ := r + ∑ i ∈ Finset.Ico 2 r, (kC + ka * i)
    have hprop : ModularWitnessProperty (2 ^ r) (2 ^ r) (2 ^ (1 + k₀ + e2)) := by
      rw [modularWitnessProperty_def]
      intro n hn G
      rcases exists_twoModular_card_ge_half G with ⟨S, hSmod, hScard⟩
      have hcard_fin : Fintype.card (Fin n) = n := Fintype.card_fin n
      rw [hcard_fin] at hScard
      have hS_ge : 2 ^ (k₀ + e2) ≤ S.card := by
        have hpow_split : 2 ^ (1 + k₀ + e2) = 2 * 2 ^ (k₀ + e2) := by
          rw [add_assoc, pow_add, pow_one]
        omega
      have hS_real : C₀ * ((2 ^ e2 : ℕ) : ℝ) ≤ (S.card : ℝ) := by
        calc C₀ * ((2 ^ e2 : ℕ) : ℝ)
            ≤ (2 : ℝ) ^ k₀ * ((2 ^ e2 : ℕ) : ℝ) := by gcongr
          _ = ((2 ^ (k₀ + e2) : ℕ) : ℝ) := by
              have hcast : ((2 : ℝ) ^ k₀) = ((2 ^ k₀ : ℕ) : ℝ) := by norm_cast
              rw [hcast, ← Nat.cast_mul, ← pow_add]
          _ ≤ (S.card : ℝ) := by exact_mod_cast hS_ge
      rcases h1.2 (2 ^ e2) Nat.one_le_two_pow G S hSmod hS_real with ⟨W2, _, hW2mod, hW2card⟩
      have hW2mod' : IsModular G (2 ^ 2) W2 := by simpa using hW2mod
      rcases dyadic_ladder_step h2 hkC hka hr2 (r - 2) 2 (le_refl 2) (by omega) G W2 hW2mod'
          hW2card with ⟨W, _, hWmod, hWcard⟩
      exact ⟨W, hWmod, hWcard⟩
    have hsum_le : ∑ i ∈ Finset.Ico 2 r, (kC + ka * i) ≤ r * (kC + ka * r) := by
      calc ∑ i ∈ Finset.Ico 2 r, (kC + ka * i)
          ≤ ∑ _i ∈ Finset.Ico 2 r, (kC + ka * r) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hir : i < r := (Finset.mem_Ico.mp hi).2
            gcongr
        _ = (Finset.Ico 2 r).card * (kC + ka * r) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ r * (kC + ka * r) := by
            have hcard_le : (Finset.Ico 2 r).card ≤ r := by
              rw [Nat.card_Ico]
              omega
            exact Nat.mul_le_mul_right _ hcard_le
    have hexp_le : 1 + k₀ + e2 ≤ A * (r + 1) ^ 2 := by
      have h1 : 1 + r ≤ 2 * (r + 1) ^ 2 := by nlinarith
      have h2' : k₀ ≤ k₀ * (r + 1) ^ 2 := Nat.le_mul_of_pos_right k₀ (by positivity)
      have h3 : r * kC ≤ kC * (r + 1) ^ 2 := by
        rw [mul_comm r kC]
        exact Nat.mul_le_mul_left kC (by nlinarith)
      have h4 : r * (ka * r) ≤ ka * (r + 1) ^ 2 := by
        have hrr : r * (ka * r) = ka * r ^ 2 := by ring
        rw [hrr]
        exact Nat.mul_le_mul_left ka (by nlinarith)
      have hA_eq : A * (r + 1) ^ 2 =
          2 * (r + 1) ^ 2 + k₀ * (r + 1) ^ 2 + kC * (r + 1) ^ 2 + ka * (r + 1) ^ 2 := by
        dsimp only [A]
        ring
      have hsum_mul : r * (kC + ka * r) = r * kC + r * (ka * r) := by ring
      dsimp only [e2]
      omega
    exact le_trans (modularWitnessThreshold_le hprop)
      (Nat.pow_le_pow_right (by omega) hexp_le)

/-- Real-valued form of the modular-witness threshold bound. -/
theorem conditional_dyadic_threshold_bound_real {C a C₀ : ℝ}
    (h1 : FirstBitLiftProperty C₀) (h2 : HigherBitLiftProperty C a) :
    ∃ A : ℕ, 0 < A ∧ ∀ r : ℕ, 1 ≤ r →
      (modularWitnessThreshold (2 ^ r) (2 ^ r) : ℝ) ≤
        (2 : ℝ) ^ ((A : ℝ) * ((r : ℝ) + 1) ^ 2) := by
  rcases conditional_dyadic_threshold_bound h1 h2 with ⟨A, hApos, hbound⟩
  refine ⟨A, hApos, fun r hr => ?_⟩
  have hnat : ((modularWitnessThreshold (2 ^ r) (2 ^ r) : ℕ) : ℝ) ≤
      ((2 ^ (A * (r + 1) ^ 2) : ℕ) : ℝ) := by
    exact_mod_cast hbound r hr
  calc (modularWitnessThreshold (2 ^ r) (2 ^ r) : ℝ)
      ≤ ((2 ^ (A * (r + 1) ^ 2) : ℕ) : ℝ) := hnat
    _ = (2 : ℝ) ^ ((A * (r + 1) ^ 2 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        norm_cast
    _ = (2 : ℝ) ^ ((A : ℝ) * ((r : ℝ) + 1) ^ 2) := by
        congr 1
        push_cast
        ring

/-- Superlogarithmic growth of `F(n)` deduced from a quadratic-exponent bound on
`M(2^r, 2^r)`. -/
theorem superlog_of_quadratic_threshold_bound {A : ℕ} (hA : 0 < A)
    (hbound : ∀ r : ℕ, 1 ≤ r →
      modularWitnessThreshold (2 ^ r) (2 ^ r) ≤ 2 ^ (A * (r + 1) ^ 2)) :
    Filter.Tendsto (fun n : ℕ => (minMaxRegularInducedSize n : ℝ) / Real.log (n : ℝ))
      Filter.atTop Filter.atTop := by
  have hF_ge : ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, 2 ^ (A * (r + 1) ^ 2) ≤ n →
      2 ^ r ≤ minMaxRegularInducedSize n := by
    intro r hr n hn
    rw [le_minMaxRegularInducedSize_iff]
    intro G
    have hthr : modularWitnessThreshold (2 ^ r) (2 ^ r) ≤ n := le_trans (hbound r hr) hn
    have hprop := modularWitnessProperty_threshold (2 ^ r) (2 ^ r)
    rw [modularWitnessProperty_def] at hprop
    rcases hprop n hthr G with ⟨U, hUmod, hUcard⟩
    have hreg : IsRegularInduced G U := terminal_modular_criterion hUmod (le_of_eq hUcard)
    rw [← hUcard]
    exact card_le_maxRegularInducedSize hreg
  rw [Filter.tendsto_atTop_atTop]
  intro M
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  let r₀ : ℕ := max 10 (Nat.ceil (max M 0 * (4 * (A : ℝ) * Real.log 2)))
  refine ⟨2 ^ (A * (r₀ + 1) ^ 2), fun n hn => ?_⟩
  have hex : ∃ r : ℕ, n < 2 ^ (A * (r + 2) ^ 2) := by
    refine ⟨n, ?_⟩
    have hle : n ≤ A * (n + 2) ^ 2 := by nlinarith
    exact lt_of_le_of_lt hle Nat.lt_two_pow_self
  classical
  let r : ℕ := Nat.find hex
  have hr_upper : n < 2 ^ (A * (r + 2) ^ 2) := Nat.find_spec hex
  have hr₀_le : r₀ ≤ r := by
    by_contra hlt
    have hle : r + 2 ≤ r₀ + 1 := by omega
    have hpow_le : 2 ^ (A * (r + 2) ^ 2) ≤ 2 ^ (A * (r₀ + 1) ^ 2) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hle 2))
    exact not_lt_of_ge (le_trans hpow_le hn) hr_upper
  have hr10 : 10 ≤ r := le_trans (le_max_left _ _) hr₀_le
  have hr1 : 1 ≤ r := by omega
  have hr_lower : 2 ^ (A * (r + 1) ^ 2) ≤ n := by
    have hmin := Nat.find_min hex (m := r - 1) (by omega)
    have heq : r - 1 + 2 = r + 1 := by omega
    rw [heq] at hmin
    exact le_of_not_gt hmin
  have hFn : 2 ^ r ≤ minMaxRegularInducedSize n := hF_ge r hr1 n hr_lower
  have hn_ge2 : 2 ≤ n := by
    have h1 : 2 ≤ 2 ^ (A * (r + 1) ^ 2) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (A * (r + 1) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    exact le_trans h1 hr_lower
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_le : Real.log (n : ℝ) ≤ (A : ℝ) * ((r : ℝ) + 2) ^ 2 * Real.log 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlt_real : (n : ℝ) ≤ ((2 ^ (A * (r + 2) ^ 2) : ℕ) : ℝ) := by
      exact_mod_cast le_of_lt hr_upper
    calc Real.log (n : ℝ)
        ≤ Real.log ((2 ^ (A * (r + 2) ^ 2) : ℕ) : ℝ) := Real.log_le_log hn_pos hlt_real
      _ = Real.log ((2 : ℝ) ^ (A * (r + 2) ^ 2)) := by norm_cast
      _ = ((A * (r + 2) ^ 2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
      _ = (A : ℝ) * ((r : ℝ) + 2) ^ 2 * Real.log 2 := by push_cast; ring
  have hcube : (r : ℝ) ^ 3 ≤ ((2 ^ r : ℕ) : ℝ) := by
    exact_mod_cast cube_le_two_pow r hr10
  have hM_le : M * (4 * (A : ℝ) * Real.log 2) ≤ (r : ℝ) := by
    have h1 : M * (4 * (A : ℝ) * Real.log 2) ≤
        max M 0 * (4 * (A : ℝ) * Real.log 2) := by
      have hpos : 0 ≤ 4 * (A : ℝ) * Real.log 2 := by positivity
      exact mul_le_mul_of_nonneg_right (le_max_left M 0) hpos
    have hceil_le : Nat.ceil (max M 0 * (4 * (A : ℝ) * Real.log 2)) ≤ r₀ := le_max_right 10 _
    have h2 : max M 0 * (4 * (A : ℝ) * Real.log 2) ≤ (r₀ : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hceil_le)
    have h3 : (r₀ : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr₀_le
    exact le_trans (le_trans h1 h2) h3
  have hr_real_ge : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10
  have hr2_le : ((r : ℝ) + 2) ^ 2 ≤ 4 * (r : ℝ) ^ 2 := by nlinarith
  have hden_le : (A : ℝ) * ((r : ℝ) + 2) ^ 2 * Real.log 2 ≤
      4 * (A : ℝ) * (r : ℝ) ^ 2 * Real.log 2 := by
    have hpos : 0 ≤ (A : ℝ) * Real.log 2 := by positivity
    nlinarith
  have hM_log : M * Real.log (n : ℝ) ≤ (minMaxRegularInducedSize n : ℝ) := by
    have hFn_real : ((2 ^ r : ℕ) : ℝ) ≤ (minMaxRegularInducedSize n : ℝ) := by
      exact_mod_cast hFn
    by_cases hM0 : M ≤ 0
    · have hmul : M * Real.log (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hM0 (le_of_lt hlog_pos)
      exact le_trans hmul (Nat.cast_nonneg _)
    · push Not at hM0
      have hstep1 : M * Real.log (n : ℝ) ≤ M * ((A : ℝ) * ((r : ℝ) + 2) ^ 2 * Real.log 2) :=
        mul_le_mul_of_nonneg_left hlog_le (le_of_lt hM0)
      have hstep2 : M * ((A : ℝ) * ((r : ℝ) + 2) ^ 2 * Real.log 2) ≤
          M * (4 * (A : ℝ) * (r : ℝ) ^ 2 * Real.log 2) :=
        mul_le_mul_of_nonneg_left hden_le (le_of_lt hM0)
      have hstep3 : M * (4 * (A : ℝ) * (r : ℝ) ^ 2 * Real.log 2) ≤ (r : ℝ) ^ 3 := by
        have hrew : M * (4 * (A : ℝ) * (r : ℝ) ^ 2 * Real.log 2) =
            (M * (4 * (A : ℝ) * Real.log 2)) * (r : ℝ) ^ 2 := by ring
        rw [hrew]
        have hr2_nn : 0 ≤ (r : ℝ) ^ 2 := by positivity
        calc (M * (4 * (A : ℝ) * Real.log 2)) * (r : ℝ) ^ 2
            ≤ (r : ℝ) * (r : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hM_le hr2_nn
          _ = (r : ℝ) ^ 3 := by ring
      exact le_trans (le_trans (le_trans hstep1 hstep2) hstep3) (le_trans hcube hFn_real)
  exact (le_div_iff₀ hlog_pos).mpr hM_log

/-- Conditional dyadic threshold theorem: polynomial-loss exact-size dyadic lifting implies both
the quadratic-exponent threshold bound `M(2^r, 2^r) ≤ 2^(A (r + 1)^2)` and superlogarithmic growth
`F(n) / log n → ∞`. -/
theorem conditional_dyadic_threshold {C a C₀ : ℝ}
    (h1 : FirstBitLiftProperty C₀) (h2 : HigherBitLiftProperty C a) :
    (∃ A : ℕ, 0 < A ∧ ∀ r : ℕ, 1 ≤ r →
      modularWitnessThreshold (2 ^ r) (2 ^ r) ≤ 2 ^ (A * (r + 1) ^ 2)) ∧
    Filter.Tendsto (fun n : ℕ => (minMaxRegularInducedSize n : ℝ) / Real.log (n : ℝ))
      Filter.atTop Filter.atTop := by
  rcases conditional_dyadic_threshold_bound h1 h2 with ⟨A, hApos, hbound⟩
  exact ⟨⟨A, hApos, hbound⟩, superlog_of_quadratic_threshold_bound hApos hbound⟩

/-! ### Exact-size dyadic lifting conjectures (§7) -/

/-- Polynomial dyadic lifting conjecture: there exist positive constants `C, a, C₀` satisfying
both the first-bit and higher-bit exact-size modular lifting properties. -/
def PolynomialDyadicLiftingConjecture : Prop :=
  ∃ C a C₀ : ℝ, FirstBitLiftProperty C₀ ∧ HigherBitLiftProperty C a

lemma polynomialDyadicLiftingConjecture_def :
    PolynomialDyadicLiftingConjecture =
      ∃ C a C₀ : ℝ, FirstBitLiftProperty C₀ ∧ HigherBitLiftProperty C a := by
  rfl

/-- Finite first-bit obstruction elimination conjecture: there exists `C₀ > 0` such that every
`2`-modular witness of size at least `C₀ * m` contains a `4`-modular witness of exact size `m`. -/
def FirstBitObstructionConjecture : Prop :=
  ∃ C₀ : ℝ, FirstBitLiftProperty C₀

lemma firstBitObstructionConjecture_def :
    FirstBitObstructionConjecture = ∃ C₀ : ℝ, FirstBitLiftProperty C₀ := by
  rfl

/-- Higher-bit affine obstruction elimination conjecture: there exist `C, a > 0` such that for
every `q = 2^j ≥ 4`, every `q`-modular witness `A` of size at least `C * q^a * m` contains a
subset `W ⊆ A` of exact size `m` satisfying the affine lift criterion. -/
def HigherBitAffineObstructionConjecture : Prop :=
  ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
    ∀ (j : ℕ), 2 ≤ j → ∀ (m : ℕ), 1 ≤ m →
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)),
        IsModular G (2 ^ j) A → C * ((2 ^ j : ℕ) : ℝ) ^ a * (m : ℝ) ≤ (A.card : ℝ) →
          ∃ W ⊆ A, W.card = m ∧
            ∃ (d : ℕ) (b : Fin n → ZMod 2), IsTopBitLabel G (2 ^ j) A d b ∧
              ∃ c : ℤ, ∀ v ∈ W,
                ((tailCount G (A \ W) v : ℤ) - (2 ^ j : ℤ) * ((b v).val : ℤ)) ≡
                  c [ZMOD (2 * (2 ^ j : ℤ))]

lemma higherBitAffineObstructionConjecture_def :
    HigherBitAffineObstructionConjecture =
      ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
        ∀ (j : ℕ), 2 ≤ j → ∀ (m : ℕ), 1 ≤ m →
          ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)),
            IsModular G (2 ^ j) A → C * ((2 ^ j : ℕ) : ℝ) ^ a * (m : ℝ) ≤ (A.card : ℝ) →
              ∃ W ⊆ A, W.card = m ∧
                ∃ (d : ℕ) (b : Fin n → ZMod 2), IsTopBitLabel G (2 ^ j) A d b ∧
                  ∃ c : ℤ, ∀ v ∈ W,
                    ((tailCount G (A \ W) v : ℤ) - (2 ^ j : ℤ) * ((b v).val : ℤ)) ≡
                      c [ZMOD (2 * (2 ^ j : ℤ))] := by
  rfl

private lemma isModular_two_mul_iff_exists_topBit_affine [DecidableEq V]
    {G : SimpleGraph V} {q : ℕ} (hq : 0 < q) {A W : Finset V}
    (hA : IsModular G q A) (hWA : W ⊆ A) :
    IsModular G (2 * q) W ↔
      ∃ (d : ℕ) (b : V → ZMod 2), IsTopBitLabel G q A d b ∧
        ∃ c : ℤ, ∀ v ∈ W,
          ((tailCount G (A \ W) v : ℤ) - (q : ℤ) * ((b v).val : ℤ)) ≡
            c [ZMOD (2 * (q : ℤ))] := by
  constructor
  · intro hW
    rcases isModular_iff_exists_residue.mp hW with ⟨r, hr⟩
    rcases exists_topBitLabel hq hA with ⟨d, b, hb⟩
    refine ⟨d, b, hb, (d : ℤ) - (r : ℤ), fun v hv => ?_⟩
    rw [isTopBitLabel_def] at hb
    have hsum : inducedDeg G W v + tailCount G (A \ W) v = inducedDeg G A v :=
      inducedDeg_add_tailCount G hWA v
    have hA_z : (inducedDeg G A v : ℤ) ≡
        (d : ℤ) + (q : ℤ) * ((b v).val : ℤ) [ZMOD (2 * (q : ℤ))] := by
      exact_mod_cast hb v (hWA hv)
    have hW_z : (inducedDeg G W v : ℤ) ≡ (r : ℤ) [ZMOD (2 * (q : ℤ))] := by
      exact_mod_cast hr v hv
    have hrew : (tailCount G (A \ W) v : ℤ) - (q : ℤ) * ((b v).val : ℤ) =
        ((inducedDeg G A v : ℤ) - (inducedDeg G W v : ℤ)) - (q : ℤ) * ((b v).val : ℤ) := by
      have hsum_z : (inducedDeg G W v : ℤ) + (tailCount G (A \ W) v : ℤ) =
          (inducedDeg G A v : ℤ) := by exact_mod_cast hsum
      linarith
    rw [hrew]
    have hsub := (hA_z.sub hW_z).sub_right ((q : ℤ) * ((b v).val : ℤ))
    have hsimpl : (d : ℤ) + (q : ℤ) * ((b v).val : ℤ) - (r : ℤ) - (q : ℤ) * ((b v).val : ℤ) =
        (d : ℤ) - (r : ℤ) := by ring
    rwa [hsimpl] at hsub
  · rintro ⟨d, b, hb, c, hc⟩
    rw [isTopBitLabel_def] at hb
    have hdeg_mod : ∀ v ∈ W,
        (inducedDeg G W v : ℤ) ≡ (d : ℤ) - c [ZMOD (2 * (q : ℤ))] := by
      intro v hv
      have hsum : (inducedDeg G W v : ℤ) + (tailCount G (A \ W) v : ℤ) =
          (inducedDeg G A v : ℤ) := by exact_mod_cast inducedDeg_add_tailCount G hWA v
      have hA_z : (inducedDeg G A v : ℤ) ≡
          (d : ℤ) + (q : ℤ) * ((b v).val : ℤ) [ZMOD (2 * (q : ℤ))] := by
        exact_mod_cast hb v (hWA hv)
      have hdiff := hA_z.sub (hc v hv)
      have hlhs : (inducedDeg G A v : ℤ) -
          ((tailCount G (A \ W) v : ℤ) - (q : ℤ) * ((b v).val : ℤ)) =
          (inducedDeg G W v : ℤ) + (q : ℤ) * ((b v).val : ℤ) := by linarith
      have hrhs : (d : ℤ) + (q : ℤ) * ((b v).val : ℤ) - c =
          ((d : ℤ) - c) + (q : ℤ) * ((b v).val : ℤ) := by ring
      rw [hlhs, hrhs] at hdiff
      exact Int.ModEq.add_right_cancel' _ hdiff
    rw [isModular_iff]
    intro u hu v hv
    have huv_z : (inducedDeg G W u : ℤ) ≡ (inducedDeg G W v : ℤ) [ZMOD (2 * (q : ℤ))] :=
      (hdeg_mod u hu).trans (hdeg_mod v hv).symm
    exact_mod_cast huv_z

/-- The polynomial dyadic lifting conjecture implies superlogarithmic growth of `F(n)`. -/
theorem polynomialDyadicLifting_implies_superlog (h : PolynomialDyadicLiftingConjecture) :
    Filter.Tendsto (fun n : ℕ => (minMaxRegularInducedSize n : ℝ) / Real.log (n : ℝ))
      Filter.atTop Filter.atTop := by
  rcases h with ⟨_, _, _, h1, h2⟩
  exact (conditional_dyadic_threshold h1 h2).2

/-- The polynomial dyadic lifting conjecture is equivalent to the conjunction of the first-bit
obstruction conjecture and the higher-bit affine obstruction conjecture. -/
theorem polynomialDyadicLifting_iff_conj_parts :
    PolynomialDyadicLiftingConjecture ↔
      FirstBitObstructionConjecture ∧ HigherBitAffineObstructionConjecture := by
  have hhigher_iff : ∀ C a : ℝ,
      HigherBitLiftProperty C a ↔
        (0 < C ∧ 0 < a ∧
          ∀ (j : ℕ), 2 ≤ j → ∀ (m : ℕ), 1 ≤ m →
            ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)),
              IsModular G (2 ^ j) A → C * ((2 ^ j : ℕ) : ℝ) ^ a * (m : ℝ) ≤ (A.card : ℝ) →
                ∃ W ⊆ A, W.card = m ∧
                  ∃ (d : ℕ) (b : Fin n → ZMod 2), IsTopBitLabel G (2 ^ j) A d b ∧
                    ∃ c : ℤ, ∀ v ∈ W,
                      ((tailCount G (A \ W) v : ℤ) - (2 ^ j : ℤ) * ((b v).val : ℤ)) ≡
                        c [ZMOD (2 * (2 ^ j : ℤ))]) := by
    intro C a
    rw [higherBitLiftProperty_def]
    constructor
    · rintro ⟨hC, ha, hstep⟩
      refine ⟨hC, ha, fun j hj m hm n G A hA hcard => ?_⟩
      rcases hstep j hj m hm G A hA hcard with ⟨W, hWA, hWmod, hWcard⟩
      have hWmod' : IsModular G (2 * 2 ^ j) W := by rwa [← pow_succ']
      have haff := (isModular_two_mul_iff_exists_topBit_affine
        (by positivity : 0 < 2 ^ j) hA hWA).mp hWmod'
      exact ⟨W, hWA, hWcard, haff⟩
    · rintro ⟨hC, ha, hstep⟩
      refine ⟨hC, ha, fun j hj m hm n G A hA hcard => ?_⟩
      rcases hstep j hj m hm G A hA hcard with ⟨W, hWA, hWcard, haff⟩
      have hWmod' : IsModular G (2 * 2 ^ j) W :=
        (isModular_two_mul_iff_exists_topBit_affine (by positivity : 0 < 2 ^ j) hA hWA).mpr haff
      have hWmod : IsModular G (2 ^ (j + 1)) W := by rwa [pow_succ']
      exact ⟨W, hWA, hWmod, hWcard⟩
  constructor
  · rintro ⟨C, a, C₀, h1, h2⟩
    exact ⟨⟨C₀, h1⟩, ⟨C, a, (hhigher_iff C a).mp h2⟩⟩
  · rintro ⟨⟨C₀, h1⟩, ⟨C, a, h2⟩⟩
    exact ⟨C, a, C₀, h1, (hhigher_iff C a).mpr h2⟩

end

end Papers.arxiv_2604_23882
