module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Frembs, Giovanni Natale, Christopher
   S. P. Wever, Philipp A. Hoehn, "An algebraically closed family of informational n-qubit
   purity invariants", arXiv:2607.24987 (v1), https://arxiv.org/abs/2607.24987. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24987.Defs

/-!
# Family of Purity-Invariant Subsets and Dual Parametrization

Formalizes the purity-invariant subset construction of `arXiv:2607.24987v1`, generalized conjugate
generator data, the four disjoint subsets forming $J(\widetilde{A}_X, \widetilde{A}_Z, g_X^Z,
g_Z^X)$, its complement $L$, the quadratic refinement indicator $\varphi$ (`phiZeroOne`), the sign
function $\phi = (-1)^\varphi$ (`phiSign`), and the dual-vector parametrization `u ⬝ᵥ v = 1`
(`PurityPair`).

## Main declarations
- `GenPurityData`, `PurityData`, `PurityPair`: generalized and canonical defining data for the
  purity-invariant family, together with the dual-vector pair parameterization.
- `GenPurityData.pieceAntiIn`, `GenPurityData.pieceAntiOut`, `GenPurityData.pieceCommInOut`,
  `GenPurityData.pieceCommOutIn`, `GenPurityData.setJ`, `GenPurityData.setL`,
  `GenPurityData.finsetJ`, `GenPurityData.finsetL`, `GenPurityData.finsetJCircle`.
- `GenPurityData.phiZeroOne`, `GenPurityData.phiSign`, `GenPurityData.phiZeroOne_decomp`,
  `PurityPair.phiZeroOne_toData`.

## Source correspondence
- `\label{def: family of purity invariants}` (`ExplicitConstruction.tex:30-56`): `PurityData`,
  `GenPurityData`, `GenPurityData.setJ`, `GenPurityData.setL`,
  `GenPurityData.pieces_pairwiseDisjoint`.
- `App-ProofNoMaxAbelianSubgroups.tex:8`, `App-ProofConstantCommutants.tex:8-17`:
  `GenPurityData.phiZeroOne`, `GenPurityData.phiSign`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2607_24987

private lemma zmod2_cases' (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Generalized purity-invariant construction data `(A, B, tA, tB, a, b)` on two disjoint maximal
Abelian subgroups `A, B` of `SympVec n` with codimension-one subgroups `tA < A`, `tB < B` and
complementary generators `a ∈ A \ tA`, `b ∈ B \ tB` commuting with `tB` and `tA`, respectively. -/
structure GenPurityData (n : ℕ) where
  /-- Number of qubits is at least one (`1 ≤ n`). -/
  hn : 1 ≤ n
  /-- First maximal Abelian subgroup `A`. -/
  A : Submodule (ZMod 2) (SympVec n)
  /-- Second maximal Abelian subgroup `B` disjoint from `A`. -/
  B : Submodule (ZMod 2) (SympVec n)
  /-- `A` is maximal Abelian. -/
  hA : IsMaxAbelian A
  /-- `B` is maximal Abelian. -/
  hB : IsMaxAbelian B
  /-- `A` and `B` intersect trivially. -/
  hAB : A ⊓ B = ⊥
  /-- Codimension-one subgroup `tA < A`. -/
  tA : Submodule (ZMod 2) (SympVec n)
  /-- Codimension-one subgroup `tB < B`. -/
  tB : Submodule (ZMod 2) (SympVec n)
  /-- `tA` is contained in `A`. -/
  htA_le : tA ≤ A
  /-- `tB` is contained in `B`. -/
  htB_le : tB ≤ B
  /-- `tA` has `ZMod 2`-dimension `n - 1`. -/
  htA_dim : Module.finrank (ZMod 2) tA = n - 1
  /-- `tB` has `ZMod 2`-dimension `n - 1`. -/
  htB_dim : Module.finrank (ZMod 2) tB = n - 1
  /-- Generator `a ∈ A \ tA` commuting with `tB`. -/
  a : SympVec n
  /-- Generator `b ∈ B \ tB` commuting with `tA`. -/
  b : SympVec n
  /-- `a` belongs to `A`. -/
  ha_mem : a ∈ A
  /-- `b` belongs to `B`. -/
  hb_mem : b ∈ B
  /-- `a` lies outside `tA`. -/
  ha_not_mem : a ∉ tA
  /-- `b` lies outside `tB`. -/
  hb_not_mem : b ∉ tB
  /-- `a` commutes symplectically with `tB`. -/
  ha_comm : ∀ y ∈ tB, sympOmega a y = 0
  /-- `b` commutes symplectically with `tA`. -/
  hb_comm : ∀ x ∈ tA, sympOmega x b = 0

/-- Purity-invariant construction data `(tAX, tAZ, gXZ, gZX)` relative to the canonical $X$- and
$Z$-type maximal Abelian subgroups `stdAX n` and `stdAZ n`. -/
structure PurityData (n : ℕ) where
  /-- Number of qubits is at least one (`1 ≤ n`). -/
  hn : 1 ≤ n
  /-- Codimension-one subgroup `\widetilde{A}_X < stdAX n`. -/
  tAX : Submodule (ZMod 2) (SympVec n)
  /-- Codimension-one subgroup `\widetilde{A}_Z < stdAZ n`. -/
  tAZ : Submodule (ZMod 2) (SympVec n)
  /-- `tAX` is contained in `stdAX n`. -/
  htAX_le : tAX ≤ stdAX n
  /-- `tAZ` is contained in `stdAZ n`. -/
  htAZ_le : tAZ ≤ stdAZ n
  /-- `tAX` has `ZMod 2`-dimension `n - 1`. -/
  htAX_dim : Module.finrank (ZMod 2) tAX = n - 1
  /-- `tAZ` has `ZMod 2`-dimension `n - 1`. -/
  htAZ_dim : Module.finrank (ZMod 2) tAZ = n - 1
  /-- Generator `g_X^Z ∈ stdAX n \ tAX` commuting with `tAZ`. -/
  gXZ : SympVec n
  /-- Generator `g_Z^X ∈ stdAZ n \ tAZ` commuting with `tAX`. -/
  gZX : SympVec n
  /-- `gXZ` belongs to `stdAX n`. -/
  hgXZ_mem : gXZ ∈ stdAX n
  /-- `gZX` belongs to `stdAZ n`. -/
  hgZX_mem : gZX ∈ stdAZ n
  /-- `gXZ` lies outside `tAX`. -/
  hgXZ_not_mem : gXZ ∉ tAX
  /-- `gZX` lies outside `tAZ`. -/
  hgZX_not_mem : gZX ∉ tAZ
  /-- `gXZ` commutes symplectically with `tAZ`. -/
  hgXZ_comm : ∀ z ∈ tAZ, sympOmega gXZ z = 0
  /-- `gZX` commutes symplectically with `tAX`. -/
  hgZX_comm : ∀ x ∈ tAX, sympOmega x gZX = 0

/-- Embedding `PurityData n` into `GenPurityData n` with `A = stdAX n`, `B = stdAZ n`. -/
def PurityData.toGen {n : ℕ} (d : PurityData n) : GenPurityData n where
  hn := d.hn
  A := stdAX n
  B := stdAZ n
  hA := isMaxAbelian_stdAX n
  hB := isMaxAbelian_stdAZ n
  hAB := stdAX_inf_stdAZ n
  tA := d.tAX
  tB := d.tAZ
  htA_le := d.htAX_le
  htB_le := d.htAZ_le
  htA_dim := d.htAX_dim
  htB_dim := d.htAZ_dim
  a := d.gXZ
  b := d.gZX
  ha_mem := d.hgXZ_mem
  hb_mem := d.hgZX_mem
  ha_not_mem := d.hgXZ_not_mem
  hb_not_mem := d.hgZX_not_mem
  ha_comm := d.hgXZ_comm
  hb_comm := d.hgZX_comm

@[simp] theorem PurityData.toGen_A {n : ℕ} (d : PurityData n) : d.toGen.A = stdAX n := by rfl
@[simp] theorem PurityData.toGen_B {n : ℕ} (d : PurityData n) : d.toGen.B = stdAZ n := by rfl
@[simp] theorem PurityData.toGen_tA {n : ℕ} (d : PurityData n) : d.toGen.tA = d.tAX := by rfl
@[simp] theorem PurityData.toGen_tB {n : ℕ} (d : PurityData n) : d.toGen.tB = d.tAZ := by rfl
@[simp] theorem PurityData.toGen_a {n : ℕ} (d : PurityData n) : d.toGen.a = d.gXZ := by rfl
@[simp] theorem PurityData.toGen_b {n : ℕ} (d : PurityData n) : d.toGen.b = d.gZX := by rfl

theorem GenPurityData.sup_eq_top {n : ℕ} (d : GenPurityData n) : d.A ⊔ d.B = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq d.A d.B
  rw [d.hAB, finrank_bot, add_zero, d.hA.finrank, d.hB.finrank, ← two_mul,
    ← finrank_sympVec n] at hdim
  exact hdim

theorem GenPurityData.omega_a_b {n : ℕ} (d : GenPurityData n) : sympOmega d.a d.b = 1 := by
  by_contra hne
  have hz : sympOmega d.a d.b = 0 := (zmod2_cases' _).resolve_right hne
  have hspanB : d.tB ⊔ Submodule.span (ZMod 2) {d.b} = d.B := by
    have hlt : d.tB < d.tB ⊔ Submodule.span (ZMod 2) {d.b} :=
      lt_of_le_of_ne le_sup_left fun heq ↦ d.hb_not_mem (heq ▸ Submodule.mem_sup_right
        (Submodule.subset_span rfl))
    have hle : d.tB ⊔ Submodule.span (ZMod 2) {d.b} ≤ d.B :=
      sup_le d.htB_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr d.hb_mem))
    have hdim_lt := Submodule.finrank_lt_finrank_of_lt (K := ZMod 2) hlt
    have hdim_le : Module.finrank (ZMod 2) ↥(d.tB ⊔ Submodule.span (ZMod 2) {d.b}) ≤ n := by
      simpa [d.hB.finrank] using Submodule.finrank_mono hle
    have hdim_eq : Module.finrank (ZMod 2) ↥(d.tB ⊔ Submodule.span (ZMod 2) {d.b}) = n := by
      have := d.htB_dim; have := d.hn; omega
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim_eq, d.hB.finrank])
  have ha_zero : d.a = 0 := by
    apply sympOmega_nondegenerate
    intro v
    have hv : v ∈ d.A ⊔ d.B := by rw [d.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hv with ⟨x, hxA, y, hyB, rfl⟩
    rw [sympOmega_add_right, d.hA.abelian d.ha_mem hxA, zero_add]
    rw [← hspanB] at hyB
    rcases Submodule.mem_sup.mp hyB with ⟨y₀, hy₀, yb, hyb, rfl⟩
    rw [Submodule.mem_span_singleton] at hyb
    rcases hyb with ⟨c, rfl⟩
    rw [sympOmega_add_right, d.ha_comm y₀ hy₀, zero_add, sympOmega_smul_right, hz, mul_zero]
  exact d.ha_not_mem (ha_zero ▸ d.tA.zero_mem)

theorem GenPurityData.span_tA_a {n : ℕ} (d : GenPurityData n) :
    d.tA ⊔ Submodule.span (ZMod 2) {d.a} = d.A := by
  have hlt : d.tA < d.tA ⊔ Submodule.span (ZMod 2) {d.a} :=
    lt_of_le_of_ne le_sup_left fun heq ↦ d.ha_not_mem (heq ▸ Submodule.mem_sup_right
      (Submodule.subset_span rfl))
  have hle : d.tA ⊔ Submodule.span (ZMod 2) {d.a} ≤ d.A :=
    sup_le d.htA_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr d.ha_mem))
  have hdim_lt := Submodule.finrank_lt_finrank_of_lt (K := ZMod 2) hlt
  have hdim_le : Module.finrank (ZMod 2) ↥(d.tA ⊔ Submodule.span (ZMod 2) {d.a}) ≤ n := by
    simpa [d.hA.finrank] using Submodule.finrank_mono hle
  have hdim_eq : Module.finrank (ZMod 2) ↥(d.tA ⊔ Submodule.span (ZMod 2) {d.a}) = n := by
    have := d.htA_dim; have := d.hn; omega
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim_eq, d.hA.finrank])

theorem GenPurityData.span_tB_b {n : ℕ} (d : GenPurityData n) :
    d.tB ⊔ Submodule.span (ZMod 2) {d.b} = d.B := by
  have hlt : d.tB < d.tB ⊔ Submodule.span (ZMod 2) {d.b} :=
    lt_of_le_of_ne le_sup_left fun heq ↦ d.hb_not_mem (heq ▸ Submodule.mem_sup_right
      (Submodule.subset_span rfl))
  have hle : d.tB ⊔ Submodule.span (ZMod 2) {d.b} ≤ d.B :=
    sup_le d.htB_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr d.hb_mem))
  have hdim_lt := Submodule.finrank_lt_finrank_of_lt (K := ZMod 2) hlt
  have hdim_le : Module.finrank (ZMod 2) ↥(d.tB ⊔ Submodule.span (ZMod 2) {d.b}) ≤ n := by
    simpa [d.hB.finrank] using Submodule.finrank_mono hle
  have hdim_eq : Module.finrank (ZMod 2) ↥(d.tB ⊔ Submodule.span (ZMod 2) {d.b}) = n := by
    have := d.htB_dim; have := d.hn; omega
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim_eq, d.hB.finrank])

/-- Unique decomposition `(cA, cB, ta, tb)` of `w : SympVec n` with `ta ∈ d.tA`, `tb ∈ d.tB`,
such that `w = (cA • d.a + ta) + (cB • d.b + tb)`. -/
noncomputable def GenPurityData.decomp {n : ℕ} (d : GenPurityData n) (w : SympVec n) :
    ZMod 2 × ZMod 2 × SympVec n × SympVec n :=
  let cA := sympOmega w d.b
  let cB := sympOmega w d.a
  let p := Submodule.mem_sup.mp (by rw [d.sup_eq_top]; trivial : w ∈ d.A ⊔ d.B)
  (cA, cB, p.choose - cA • d.a, p.choose_spec.2.choose - cB • d.b)

theorem GenPurityData.decomp_spec {n : ℕ} (d : GenPurityData n) (w : SympVec n) :
    let q := d.decomp w
    q.2.2.1 ∈ d.tA ∧ q.2.2.2 ∈ d.tB ∧
      w = (q.1 • d.a + q.2.2.1) + (q.2.1 • d.b + q.2.2.2) := by
  dsimp [GenPurityData.decomp]
  set p := Submodule.mem_sup.mp (by rw [d.sup_eq_top]; trivial : w ∈ d.A ⊔ d.B)
  set wA := p.choose
  have hwA : wA ∈ d.A := p.choose_spec.1
  set wB := p.choose_spec.2.choose
  have hwB : wB ∈ d.B := p.choose_spec.2.choose_spec.1
  have hwsum : wA + wB = w := p.choose_spec.2.choose_spec.2
  have hwA_dec : ∃ ta ∈ d.tA, ∃ c : ZMod 2, wA = c • d.a + ta := by
    have hmem : wA ∈ d.tA ⊔ Submodule.span (ZMod 2) {d.a} := d.span_tA_a ▸ hwA
    rcases Submodule.mem_sup.mp hmem with ⟨ta, hta, u, hu, hadd⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    exact ⟨ta, hta, c, by rw [← hadd, add_comm]⟩
  have hwB_dec : ∃ tb ∈ d.tB, ∃ c : ZMod 2, wB = c • d.b + tb := by
    have hmem : wB ∈ d.tB ⊔ Submodule.span (ZMod 2) {d.b} := d.span_tB_b ▸ hwB
    rcases Submodule.mem_sup.mp hmem with ⟨tb, htb, u, hu, hadd⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    exact ⟨tb, htb, c, by rw [← hadd, add_comm]⟩
  rcases hwA_dec with ⟨ta, hta, c₁, hc₁⟩
  rcases hwB_dec with ⟨tb, htb, c₂, hc₂⟩
  have hcA : sympOmega w d.b = c₁ := by
    rw [← hwsum, hc₁, hc₂, sympOmega_add_left, sympOmega_add_left, sympOmega_smul_left,
      d.omega_a_b, mul_one, d.hb_comm ta hta, add_zero,
      d.hB.abelian (hc₂ ▸ hwB) d.hb_mem, add_zero]
  have hcB : sympOmega w d.a = c₂ := by
    rw [← hwsum, hc₁, hc₂, sympOmega_add_left, d.hA.abelian (hc₁ ▸ hwA) d.ha_mem,
      zero_add, sympOmega_add_left, sympOmega_smul_left, sympOmega_comm d.b d.a, d.omega_a_b,
      mul_one, sympOmega_comm tb d.a, d.ha_comm tb htb, add_zero]
  rw [hcA, hcB]
  refine ⟨?_, ?_, ?_⟩
  · have hsub : wA - c₁ • d.a = ta := by rw [hc₁]; abel
    rw [hsub]; exact hta
  · have hsub : wB - c₂ • d.b = tb := by rw [hc₂]; abel
    rw [hsub]; exact htb
  · abel_nf; exact hwsum.symm

theorem GenPurityData.decomp_unique {n : ℕ} (d : GenPurityData n)
    {c₁ c₁' c₂ c₂' : ZMod 2} {ta ta' tb tb' : SympVec n}
    (hta : ta ∈ d.tA) (hta' : ta' ∈ d.tA) (htb : tb ∈ d.tB) (htb' : tb' ∈ d.tB)
    (heq : (c₁ • d.a + ta) + (c₂ • d.b + tb) = (c₁' • d.a + ta') + (c₂' • d.b + tb')) :
    c₁ = c₁' ∧ c₂ = c₂' ∧ ta = ta' ∧ tb = tb' := by
  have hc₁ : c₁ = c₁' := by
    have h1 := congrArg (fun z ↦ sympOmega z d.b) heq
    have lhs_eq : sympOmega ((c₁ • d.a + ta) + (c₂ • d.b + tb)) d.b = c₁ := by
      rw [sympOmega_add_left, sympOmega_add_left, sympOmega_smul_left, d.omega_a_b, mul_one,
        d.hb_comm ta hta, add_zero, sympOmega_add_left, sympOmega_smul_left, sympOmega_self,
        mul_zero, zero_add, d.hB.abelian (d.htB_le htb) d.hb_mem, add_zero]
    have rhs_eq : sympOmega ((c₁' • d.a + ta') + (c₂' • d.b + tb')) d.b = c₁' := by
      rw [sympOmega_add_left, sympOmega_add_left, sympOmega_smul_left, d.omega_a_b, mul_one,
        d.hb_comm ta' hta', add_zero, sympOmega_add_left, sympOmega_smul_left, sympOmega_self,
        mul_zero, zero_add, d.hB.abelian (d.htB_le htb') d.hb_mem, add_zero]
    rwa [lhs_eq, rhs_eq] at h1
  have hc₂ : c₂ = c₂' := by
    have h2 := congrArg (fun z ↦ sympOmega z d.a) heq
    have lhs_eq : sympOmega ((c₁ • d.a + ta) + (c₂ • d.b + tb)) d.a = c₂ := by
      rw [sympOmega_add_left, sympOmega_add_left, sympOmega_smul_left, sympOmega_self, mul_zero,
        zero_add, d.hA.abelian (d.htA_le hta) d.ha_mem, zero_add, sympOmega_add_left,
        sympOmega_smul_left, sympOmega_comm d.b d.a, d.omega_a_b, mul_one,
        sympOmega_comm tb d.a, d.ha_comm tb htb, add_zero]
    have rhs_eq : sympOmega ((c₁' • d.a + ta') + (c₂' • d.b + tb')) d.a = c₂' := by
      rw [sympOmega_add_left, sympOmega_add_left, sympOmega_smul_left, sympOmega_self, mul_zero,
        zero_add, d.hA.abelian (d.htA_le hta') d.ha_mem, zero_add, sympOmega_add_left,
        sympOmega_smul_left, sympOmega_comm d.b d.a, d.omega_a_b, mul_one,
        sympOmega_comm tb' d.a, d.ha_comm tb' htb', add_zero]
    rwa [lhs_eq, rhs_eq] at h2
  subst hc₁ hc₂
  have hdiff : ta - ta' = tb' - tb := by
    have := sub_eq_zero.mpr heq
    rw [← sub_eq_zero]
    abel_nf at this ⊢
    exact this
  have hmemA : ta - ta' ∈ d.A := d.htA_le (d.tA.sub_mem hta hta')
  have hmemB : ta - ta' ∈ d.B := hdiff ▸ d.htB_le (d.tB.sub_mem htb' htb)
  have h0 : ta - ta' = 0 := by
    rw [← Submodule.mem_bot (R := ZMod 2), ← d.hAB]
    exact ⟨hmemA, hmemB⟩
  have hta_eq : ta = ta' := sub_eq_zero.mp h0
  rw [hta_eq, sub_self] at hdiff
  exact ⟨rfl, rfl, hta_eq, (sub_eq_zero.mp hdiff.symm).symm⟩

/-! ### 1. The four disjoint pieces of $J$, the set $J$ and complement $L$ -/

/-- Piece 1: `J_{\{\tA, \tB\}} = {ta + tb | ta ∈ tA, tb ∈ tB, ω(ta, tb) = 0}`. -/
def GenPurityData.pieceAntiIn {n : ℕ} (d : GenPurityData n) : Set (SympVec n) :=
  setAntiComm (d.tA : Set (SympVec n)) (d.tB : Set (SympVec n))

/-- Piece 2: `J_{\{a \tA, b \tB\}}`. -/
def GenPurityData.pieceAntiOut {n : ℕ} (d : GenPurityData n) : Set (SympVec n) :=
  setAntiComm {w | ∃ ta ∈ d.tA, w = d.a + ta} {w | ∃ tb ∈ d.tB, w = d.b + tb}

/-- Piece 3: `J_{[\tA, b \tB]}`. -/
def GenPurityData.pieceCommInOut {n : ℕ} (d : GenPurityData n) : Set (SympVec n) :=
  setComm (d.tA : Set (SympVec n)) {w | ∃ tb ∈ d.tB, w = d.b + tb}

/-- Piece 4: `J_{[a \tA, \tB]}`. -/
def GenPurityData.pieceCommOutIn {n : ℕ} (d : GenPurityData n) : Set (SympVec n) :=
  setComm {w | ∃ ta ∈ d.tA, w = d.a + ta} (d.tB : Set (SympVec n))

/-- The purity-invariant subset $J \subset \widetilde{\mathcal{P}}_n$ as a `Set (SympVec n)`. -/
def GenPurityData.setJ {n : ℕ} (d : GenPurityData n) : Set (SympVec n) :=
  d.pieceAntiIn ∪ d.pieceAntiOut ∪ d.pieceCommInOut ∪ d.pieceCommOutIn

/-- The complement $L = \widetilde{\mathcal{P}}_n \setminus J$ as a `Set (SympVec n)`. -/
def GenPurityData.setL {n : ℕ} (d : GenPurityData n) : Set (SympVec n) :=
  (d.setJ)ᶜ

/-- Finite set version of `GenPurityData.setJ`. -/
noncomputable def GenPurityData.finsetJ {n : ℕ} (d : GenPurityData n) : Finset (SympVec n) := by
  classical
  exact Finset.univ.filter fun w ↦ w ∈ d.setJ

/-- Finite set version of `GenPurityData.setL`. -/
noncomputable def GenPurityData.finsetL {n : ℕ} (d : GenPurityData n) : Finset (SympVec n) := by
  classical
  exact Finset.univ.filter fun w ↦ w ∈ d.setL

/-- Finite set $J^\circ = J \setminus \{\mathbf{1}\}$. -/
noncomputable def GenPurityData.finsetJCircle {n : ℕ} (d : GenPurityData n) : Finset (SympVec n) :=
  d.finsetJ.erase 0

/-- Convenience `Set` accessor `setJ` for `PurityData n`. -/
def PurityData.setJ {n : ℕ} (d : PurityData n) : Set (SympVec n) := d.toGen.setJ
/-- Convenience `Set` accessor `setL` for `PurityData n`. -/
def PurityData.setL {n : ℕ} (d : PurityData n) : Set (SympVec n) := d.toGen.setL
/-- Convenience `Finset` accessor `finsetJ` for `PurityData n`. -/
noncomputable def PurityData.finsetJ {n : ℕ} (d : PurityData n) : Finset (SympVec n) :=
  d.toGen.finsetJ
/-- Convenience `Finset` accessor `finsetL` for `PurityData n`. -/
noncomputable def PurityData.finsetL {n : ℕ} (d : PurityData n) : Finset (SympVec n) :=
  d.toGen.finsetL

/-- Definitional decomposition of `GenPurityData.setJ` into its four disjoint pieces. -/
theorem GenPurityData.setJ_def {n : ℕ} (d : GenPurityData n) :
    d.setJ = d.pieceAntiIn ∪ d.pieceAntiOut ∪ d.pieceCommInOut ∪ d.pieceCommOutIn := by
  rfl

/-- Membership in `GenPurityData.setJ` via its four pieces. -/
theorem GenPurityData.mem_setJ_iff {n : ℕ} (d : GenPurityData n) (w : SympVec n) :
    w ∈ d.setJ ↔
      w ∈ d.pieceAntiIn ∨ w ∈ d.pieceAntiOut ∨ w ∈ d.pieceCommInOut ∨ w ∈ d.pieceCommOutIn := by
  simp only [GenPurityData.setJ, Set.mem_union, or_assoc]

/-- Definitional expansion of `GenPurityData.finsetJCircle` as `d.finsetJ.erase 0`. -/
theorem GenPurityData.finsetJCircle_def {n : ℕ} (d : GenPurityData n) :
    d.finsetJCircle = d.finsetJ.erase 0 := by
  rfl

@[simp]
theorem GenPurityData.mem_finsetJ_iff {n : ℕ} (d : GenPurityData n) (w : SympVec n) :
    w ∈ d.finsetJ ↔ w ∈ d.setJ := by
  classical simp [finsetJ]

@[simp]
theorem GenPurityData.mem_finsetL_iff {n : ℕ} (d : GenPurityData n) (w : SympVec n) :
    w ∈ d.finsetL ↔ w ∉ d.setJ := by
  classical simp [finsetL, setL]

@[simp]
theorem GenPurityData.mem_finsetJCircle_iff {n : ℕ} (d : GenPurityData n) (w : SympVec n) :
    w ∈ d.finsetJCircle ↔ w ∈ d.setJ ∧ w ≠ 0 := by
  simp [finsetJCircle, Finset.mem_erase, and_comm]

@[simp]
theorem PurityData.mem_setJ_iff {n : ℕ} (d : PurityData n) (w : SympVec n) :
    w ∈ d.setJ ↔ w ∈ d.toGen.setJ := by
  rfl

@[simp]
theorem PurityData.mem_setL_iff {n : ℕ} (d : PurityData n) (w : SympVec n) :
    w ∈ d.setL ↔ w ∈ d.toGen.setL := by
  rfl

@[simp]
theorem PurityData.mem_finsetJ_iff {n : ℕ} (d : PurityData n) (w : SympVec n) :
    w ∈ d.finsetJ ↔ w ∈ d.toGen.setJ :=
  d.toGen.mem_finsetJ_iff w

@[simp]
theorem PurityData.mem_finsetL_iff {n : ℕ} (d : PurityData n) (w : SympVec n) :
    w ∈ d.finsetL ↔ w ∉ d.toGen.setJ :=
  d.toGen.mem_finsetL_iff w

theorem GenPurityData.mem_pieceAntiIn_iff {n : ℕ} (d : GenPurityData n) (w : SympVec n) :
    w ∈ d.pieceAntiIn ↔ ∃ ta ∈ d.tA, ∃ tb ∈ d.tB, sympOmega ta tb = 0 ∧ ta + tb = w :=
  mem_setAntiComm_iff _ _ _

theorem GenPurityData.mem_pieceAntiOut_iff {n : ℕ} (d : GenPurityData n) (w : SympVec n) :
    w ∈ d.pieceAntiOut ↔ ∃ ta ∈ d.tA, ∃ tb ∈ d.tB,
      sympOmega ta tb = 1 ∧ (d.a + ta) + (d.b + tb) = w := by
  simp only [pieceAntiOut, mem_setAntiComm_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, ⟨ta, hta, rfl⟩, v, ⟨tb, htb, rfl⟩, hω, rfl⟩
    refine ⟨ta, hta, tb, htb, ?_, rfl⟩
    have hom : sympOmega (d.a + ta) (d.b + tb) = 1 + sympOmega ta tb := by
      rw [sympOmega_add_left, sympOmega_add_right, sympOmega_add_right, d.omega_a_b,
        d.ha_comm tb htb, add_zero, d.hb_comm ta hta, zero_add]
    rw [hom] at hω
    refine (zmod2_cases' _).resolve_left fun hz ↦ ?_
    rw [hz] at hω; exact one_ne_zero hω
  · rintro ⟨ta, hta, tb, htb, hω, rfl⟩
    refine ⟨d.a + ta, ⟨ta, hta, rfl⟩, d.b + tb, ⟨tb, htb, rfl⟩, ?_, rfl⟩
    rw [sympOmega_add_left, sympOmega_add_right, sympOmega_add_right, d.omega_a_b,
      d.ha_comm tb htb, add_zero, d.hb_comm ta hta, zero_add, hω]
    decide

theorem GenPurityData.mem_pieceCommInOut_iff {n : ℕ} (d : GenPurityData n) (w : SympVec n) :
    w ∈ d.pieceCommInOut ↔ ∃ ta ∈ d.tA, ∃ tb ∈ d.tB,
      sympOmega ta tb = 1 ∧ ta + (d.b + tb) = w := by
  simp only [pieceCommInOut, mem_setComm_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ta, hta, v, ⟨tb, htb, rfl⟩, hω, rfl⟩
    refine ⟨ta, hta, tb, htb, ?_, rfl⟩
    simpa [d.hb_comm ta hta] using hω
  · rintro ⟨ta, hta, tb, htb, hω, rfl⟩
    exact ⟨ta, hta, d.b + tb, ⟨tb, htb, rfl⟩, by simp [d.hb_comm ta hta, hω], rfl⟩

theorem GenPurityData.mem_pieceCommOutIn_iff {n : ℕ} (d : GenPurityData n) (w : SympVec n) :
    w ∈ d.pieceCommOutIn ↔ ∃ ta ∈ d.tA, ∃ tb ∈ d.tB,
      sympOmega ta tb = 1 ∧ (d.a + ta) + tb = w := by
  simp only [pieceCommOutIn, mem_setComm_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, ⟨ta, hta, rfl⟩, tb, htb, hω, rfl⟩
    refine ⟨ta, hta, tb, htb, ?_, rfl⟩
    simpa [d.ha_comm tb htb] using hω
  · rintro ⟨ta, hta, tb, htb, hω, rfl⟩
    exact ⟨d.a + ta, ⟨ta, hta, rfl⟩, tb, htb, by simp [d.ha_comm tb htb, hω], rfl⟩

theorem GenPurityData.pieces_pairwiseDisjoint {n : ℕ} (d : GenPurityData n) :
    Disjoint d.pieceAntiIn d.pieceAntiOut ∧
    Disjoint d.pieceAntiIn d.pieceCommInOut ∧
    Disjoint d.pieceAntiIn d.pieceCommOutIn ∧
    Disjoint d.pieceAntiOut d.pieceCommInOut ∧
    Disjoint d.pieceAntiOut d.pieceCommOutIn ∧
    Disjoint d.pieceCommInOut d.pieceCommOutIn := by
  have dis : ∀ {c₁ c₂ c₁' c₂' : ZMod 2} (hne : (c₁, c₂) ≠ (c₁', c₂')),
      ∀ w : SympVec n,
        (∃ ta ∈ d.tA, ∃ tb ∈ d.tB, (c₁ • d.a + ta) + (c₂ • d.b + tb) = w) →
        (∃ ta' ∈ d.tA, ∃ tb' ∈ d.tB, (c₁' • d.a + ta') + (c₂' • d.b + tb') = w) → False := by
    intro c₁ c₂ c₁' c₂' hne w ⟨ta, hta, tb, htb, heq1⟩ ⟨ta', hta', tb', htb', heq2⟩
    obtain ⟨hc₁, hc₂, _⟩ := d.decomp_unique hta hta' htb htb' (heq1.trans heq2.symm)
    exact hne (Prod.ext hc₁ hc₂)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; intro w h1 h2
    rw [d.mem_pieceAntiIn_iff] at h1; rw [d.mem_pieceAntiOut_iff] at h2
    rcases h1 with ⟨ta, hta, tb, htb, _, h1⟩; rcases h2 with ⟨ta', hta', tb', htb', _, h2⟩
    exact dis (by decide : ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1)) w
      ⟨ta, hta, tb, htb, by simpa using h1⟩ ⟨ta', hta', tb', htb', by simpa using h2⟩
  · rw [Set.disjoint_left]; intro w h1 h2
    rw [d.mem_pieceAntiIn_iff] at h1; rw [d.mem_pieceCommInOut_iff] at h2
    rcases h1 with ⟨ta, hta, tb, htb, _, h1⟩; rcases h2 with ⟨ta', hta', tb', htb', _, h2⟩
    exact dis (by decide : ((0 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1)) w
      ⟨ta, hta, tb, htb, by simpa using h1⟩ ⟨ta', hta', tb', htb', by simpa using h2⟩
  · rw [Set.disjoint_left]; intro w h1 h2
    rw [d.mem_pieceAntiIn_iff] at h1; rw [d.mem_pieceCommOutIn_iff] at h2
    rcases h1 with ⟨ta, hta, tb, htb, _, h1⟩; rcases h2 with ⟨ta', hta', tb', htb', _, h2⟩
    exact dis (by decide : ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 0)) w
      ⟨ta, hta, tb, htb, by simpa using h1⟩ ⟨ta', hta', tb', htb', by simpa using h2⟩
  · rw [Set.disjoint_left]; intro w h1 h2
    rw [d.mem_pieceAntiOut_iff] at h1; rw [d.mem_pieceCommInOut_iff] at h2
    rcases h1 with ⟨ta, hta, tb, htb, _, h1⟩; rcases h2 with ⟨ta', hta', tb', htb', _, h2⟩
    exact dis (by decide : ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 1)) w
      ⟨ta, hta, tb, htb, by simpa using h1⟩ ⟨ta', hta', tb', htb', by simpa using h2⟩
  · rw [Set.disjoint_left]; intro w h1 h2
    rw [d.mem_pieceAntiOut_iff] at h1; rw [d.mem_pieceCommOutIn_iff] at h2
    rcases h1 with ⟨ta, hta, tb, htb, _, h1⟩; rcases h2 with ⟨ta', hta', tb', htb', _, h2⟩
    exact dis (by decide : ((1 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0)) w
      ⟨ta, hta, tb, htb, by simpa using h1⟩ ⟨ta', hta', tb', htb', by simpa using h2⟩
  · rw [Set.disjoint_left]; intro w h1 h2
    rw [d.mem_pieceCommInOut_iff] at h1; rw [d.mem_pieceCommOutIn_iff] at h2
    rcases h1 with ⟨ta, hta, tb, htb, _, h1⟩; rcases h2 with ⟨ta', hta', tb', htb', _, h2⟩
    exact dis (by decide : ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0)) w
      ⟨ta, hta, tb, htb, by simpa using h1⟩ ⟨ta', hta', tb', htb', by simpa using h2⟩

/-! ### 2. Quadratic refinement $\varphi$, sign $\phi = (-1)^\varphi$, and dual pairs -/

/-- Indicator $\varphi : \widetilde{\mathcal{P}}_n \to \mathbb{Z}_2$ with
$\varphi(P) = 0 \iff P \in J$ (`App-ProofNoMaxAbelianSubgroups.tex:8`). -/
noncomputable def GenPurityData.phiZeroOne {n : ℕ} (d : GenPurityData n) (w : SympVec n) :
    ZMod 2 := by
  classical
  exact if w ∈ d.setJ then 0 else 1

/-- Sign function $\phi(P) = (-1)^{\varphi(P)} \in \{+1, -1\} \subset \mathbb{Z}$
(`App-ProofConstantCommutants.tex:10-15`). -/
noncomputable def GenPurityData.phiSign {n : ℕ} (d : GenPurityData n) (w : SympVec n) : ℤ := by
  classical
  exact if w ∈ d.setJ then 1 else -1

@[simp]
theorem GenPurityData.phiZeroOne_eq_zero_iff {n : ℕ} (d : GenPurityData n) (w : SympVec n) :
    d.phiZeroOne w = 0 ↔ w ∈ d.setJ := by
  classical simp [phiZeroOne]

@[simp]
theorem GenPurityData.phiZeroOne_eq_one_iff {n : ℕ} (d : GenPurityData n) (w : SympVec n) :
    d.phiZeroOne w = 1 ↔ w ∈ d.setL := by
  classical simp [phiZeroOne, setL]

theorem GenPurityData.phiSign_eq_neg_one_pow {n : ℕ} (d : GenPurityData n) (w : SympVec n) :
    d.phiSign w = (-1 : ℤ) ^ (d.phiZeroOne w).val := by
  classical
  by_cases hw : w ∈ d.setJ
  · simp [phiSign, phiZeroOne, hw]
  · simp [phiSign, phiZeroOne, hw, show (1 : ZMod 2).val = 1 by rfl]

/-- Explicit closed form of `phiZeroOne` on `w = (c₁ • a + ta) + (c₂ • b + tb)`. -/
theorem GenPurityData.phiZeroOne_decomp {n : ℕ} (d : GenPurityData n)
    {c₁ c₂ : ZMod 2} {ta tb : SympVec n} (hta : ta ∈ d.tA) (htb : tb ∈ d.tB) :
    d.phiZeroOne ((c₁ • d.a + ta) + (c₂ • d.b + tb)) =
      sympOmega (c₁ • d.a + ta) (c₂ • d.b + tb) + c₁ + c₂ := by
  have hω : sympOmega (c₁ • d.a + ta) (c₂ • d.b + tb) = c₁ * c₂ + sympOmega ta tb := by
    rw [sympOmega_add_left, sympOmega_add_right, sympOmega_add_right, sympOmega_smul_left,
      sympOmega_smul_right, d.omega_a_b, mul_one, sympOmega_smul_left, d.ha_comm tb htb, mul_zero,
      add_zero, sympOmega_smul_right, d.hb_comm ta hta, mul_zero, zero_add]
  rcases zmod2_cases' c₁ with rfl | rfl <;> rcases zmod2_cases' c₂ with rfl | rfl
  · rw [hω]
    simp only [zero_smul, zero_add, add_zero, zero_mul]
    rcases zmod2_cases' (sympOmega ta tb) with hω0 | hω1
    · rw [hω0, d.phiZeroOne_eq_zero_iff]
      exact Or.inl (Or.inl (Or.inl ((d.mem_pieceAntiIn_iff _).mpr
        ⟨ta, hta, tb, htb, hω0, rfl⟩)))
    · rw [hω1, d.phiZeroOne_eq_one_iff]
      intro hw
      rcases hw with ((h | h) | h) | h
      · rw [d.mem_pieceAntiIn_iff] at h
        rcases h with ⟨ta', hta', tb', htb', hω', heq⟩
        obtain ⟨_, _, rfl, rfl⟩ :=
          d.decomp_unique (c₁ := 0) (c₁' := 0) (c₂ := 0) (c₂' := 0)
            hta' hta htb' htb (by simpa using heq)
        rw [hω'] at hω1; exact zero_ne_one hω1
      · rw [d.mem_pieceAntiOut_iff] at h
        rcases h with ⟨ta', hta', tb', htb', _, heq⟩
        obtain ⟨habs, _⟩ :=
          d.decomp_unique (c₁ := 1) (c₁' := 0) (c₂ := 1) (c₂' := 0)
            hta' hta htb' htb (by simpa using heq)
        exact one_ne_zero habs
      · rw [d.mem_pieceCommInOut_iff] at h
        rcases h with ⟨ta', hta', tb', htb', _, heq⟩
        obtain ⟨_, habs, _⟩ :=
          d.decomp_unique (c₁ := 0) (c₁' := 0) (c₂ := 1) (c₂' := 0)
            hta' hta htb' htb (by simpa using heq)
        exact one_ne_zero habs
      · rw [d.mem_pieceCommOutIn_iff] at h
        rcases h with ⟨ta', hta', tb', htb', _, heq⟩
        obtain ⟨habs, _⟩ :=
          d.decomp_unique (c₁ := 1) (c₁' := 0) (c₂ := 0) (c₂' := 0)
            hta' hta htb' htb (by simpa using heq)
        exact one_ne_zero habs
  · rw [hω]
    simp only [zero_smul, one_smul, zero_add, zero_mul, add_zero]
    rcases zmod2_cases' (sympOmega ta tb) with hω0 | hω1
    · rw [hω0, zero_add, d.phiZeroOne_eq_one_iff]
      intro hw
      rcases hw with ((h | h) | h) | h
      · rw [d.mem_pieceAntiIn_iff] at h
        rcases h with ⟨ta', hta', tb', htb', _, heq⟩
        obtain ⟨_, habs, _⟩ :=
          d.decomp_unique (c₁ := 0) (c₁' := 0) (c₂ := 0) (c₂' := 1)
            hta' hta htb' htb (by simpa using heq)
        exact zero_ne_one habs
      · rw [d.mem_pieceAntiOut_iff] at h
        rcases h with ⟨ta', hta', tb', htb', _, heq⟩
        obtain ⟨habs, _⟩ :=
          d.decomp_unique (c₁ := 1) (c₁' := 0) (c₂ := 1) (c₂' := 1)
            hta' hta htb' htb (by simpa using heq)
        exact one_ne_zero habs
      · rw [d.mem_pieceCommInOut_iff] at h
        rcases h with ⟨ta', hta', tb', htb', hω', heq⟩
        obtain ⟨_, _, rfl, rfl⟩ :=
          d.decomp_unique (c₁ := 0) (c₁' := 0) (c₂ := 1) (c₂' := 1)
            hta' hta htb' htb (by simpa using heq)
        rw [hω'] at hω0; exact one_ne_zero hω0
      · rw [d.mem_pieceCommOutIn_iff] at h
        rcases h with ⟨ta', hta', tb', htb', _, heq⟩
        obtain ⟨habs, _⟩ :=
          d.decomp_unique (c₁ := 1) (c₁' := 0) (c₂ := 0) (c₂' := 1)
            hta' hta htb' htb (by simpa using heq)
        exact one_ne_zero habs
    · rw [hω1]
      have hz2 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [hz2, d.phiZeroOne_eq_zero_iff]
      exact Or.inl (Or.inr ((d.mem_pieceCommInOut_iff _).mpr ⟨ta, hta, tb, htb, hω1, rfl⟩))
  · rw [hω]
    simp only [zero_smul, one_smul, zero_add, mul_zero, add_zero]
    rcases zmod2_cases' (sympOmega ta tb) with hω0 | hω1
    · rw [hω0, zero_add, d.phiZeroOne_eq_one_iff]
      intro hw
      rcases hw with ((h | h) | h) | h
      · rw [d.mem_pieceAntiIn_iff] at h
        rcases h with ⟨ta', hta', tb', htb', _, heq⟩
        obtain ⟨habs, _⟩ :=
          d.decomp_unique (c₁ := 0) (c₁' := 1) (c₂ := 0) (c₂' := 0)
            hta' hta htb' htb (by simpa using heq)
        exact zero_ne_one habs
      · rw [d.mem_pieceAntiOut_iff] at h
        rcases h with ⟨ta', hta', tb', htb', _, heq⟩
        obtain ⟨_, habs, _⟩ :=
          d.decomp_unique (c₁ := 1) (c₁' := 1) (c₂ := 1) (c₂' := 0)
            hta' hta htb' htb (by simpa using heq)
        exact one_ne_zero habs
      · rw [d.mem_pieceCommInOut_iff] at h
        rcases h with ⟨ta', hta', tb', htb', _, heq⟩
        obtain ⟨habs, _⟩ :=
          d.decomp_unique (c₁ := 0) (c₁' := 1) (c₂ := 1) (c₂' := 0)
            hta' hta htb' htb (by simpa using heq)
        exact zero_ne_one habs
      · rw [d.mem_pieceCommOutIn_iff] at h
        rcases h with ⟨ta', hta', tb', htb', hω', heq⟩
        obtain ⟨_, _, rfl, rfl⟩ :=
          d.decomp_unique (c₁ := 1) (c₁' := 1) (c₂ := 0) (c₂' := 0)
            hta' hta htb' htb (by simpa using heq)
        rw [hω'] at hω0; exact one_ne_zero hω0
    · rw [hω1]
      have hz2 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [hz2, d.phiZeroOne_eq_zero_iff]
      exact Or.inr ((d.mem_pieceCommOutIn_iff _).mpr ⟨ta, hta, tb, htb, hω1, rfl⟩)
  · rw [hω]
    simp only [one_smul, mul_one]
    have hadd2 : ∀ x : ZMod 2, (1 : ZMod 2) + x + 1 + 1 = 1 + x := by
      intro x; fin_cases x <;> decide
    rw [hadd2]
    rcases zmod2_cases' (sympOmega ta tb) with hω0 | hω1
    · rw [hω0, add_zero, d.phiZeroOne_eq_one_iff]
      intro hw
      rcases hw with ((h | h) | h) | h
      · rw [d.mem_pieceAntiIn_iff] at h
        rcases h with ⟨ta', hta', tb', htb', _, heq⟩
        obtain ⟨habs, _⟩ :=
          d.decomp_unique (c₁ := 0) (c₁' := 1) (c₂ := 0) (c₂' := 1)
            hta' hta htb' htb (by simpa using heq)
        exact zero_ne_one habs
      · rw [d.mem_pieceAntiOut_iff] at h
        rcases h with ⟨ta', hta', tb', htb', hω', heq⟩
        obtain ⟨_, _, rfl, rfl⟩ :=
          d.decomp_unique (c₁ := 1) (c₁' := 1) (c₂ := 1) (c₂' := 1)
            hta' hta htb' htb (by simpa using heq)
        rw [hω'] at hω0; exact one_ne_zero hω0
      · rw [d.mem_pieceCommInOut_iff] at h
        rcases h with ⟨ta', hta', tb', htb', _, heq⟩
        obtain ⟨habs, _⟩ :=
          d.decomp_unique (c₁ := 0) (c₁' := 1) (c₂ := 1) (c₂' := 1)
            hta' hta htb' htb (by simpa using heq)
        exact zero_ne_one habs
      · rw [d.mem_pieceCommOutIn_iff] at h
        rcases h with ⟨ta', hta', tb', htb', _, heq⟩
        obtain ⟨_, habs, _⟩ :=
          d.decomp_unique (c₁ := 1) (c₁' := 1) (c₂ := 0) (c₂' := 1)
            hta' hta htb' htb (by simpa using heq)
        exact zero_ne_one habs
    · rw [hω1]
      have hz2 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [hz2, d.phiZeroOne_eq_zero_iff]
      exact Or.inl (Or.inl (Or.inr ((d.mem_pieceAntiOut_iff _).mpr
        ⟨ta, hta, tb, htb, hω1, rfl⟩)))

theorem GenPurityData.zero_mem_setJ {n : ℕ} (d : GenPurityData n) : (0 : SympVec n) ∈ d.setJ :=
  Or.inl (Or.inl (Or.inl ((d.mem_pieceAntiIn_iff _).mpr
    ⟨0, d.tA.zero_mem, 0, d.tB.zero_mem, sympOmega_zero_left 0, add_zero 0⟩)))

theorem GenPurityData.a_mem_setL {n : ℕ} (d : GenPurityData n) : d.a ∈ d.setL := by
  rw [← d.phiZeroOne_eq_one_iff]
  have heq : ((1 : ZMod 2) • d.a + 0) + ((0 : ZMod 2) • d.b + 0) = d.a := by simp
  have hp := d.phiZeroOne_decomp d.tA.zero_mem d.tB.zero_mem (c₁ := 1) (c₂ := 0)
  rw [← heq, hp]
  simp

theorem GenPurityData.b_mem_setL {n : ℕ} (d : GenPurityData n) : d.b ∈ d.setL := by
  rw [← d.phiZeroOne_eq_one_iff]
  have heq : ((0 : ZMod 2) • d.a + 0) + ((1 : ZMod 2) • d.b + 0) = d.b := by simp
  have hp := d.phiZeroOne_decomp d.tA.zero_mem d.tB.zero_mem (c₁ := 0) (c₂ := 1)
  rw [← heq, hp]
  simp

/-- Dual-vector pair `(u, v) : PauliVec n × PauliVec n` with `u ⬝ᵥ v = 1`, which uniquely
parameterizes `PurityData n` via `tAX = ker (u ⬝ᵥ ·)`, `tAZ = ker (v ⬝ᵥ ·)`, `gXZ = (v, 0)`,
`gZX = (0, u)`, and `φ(x, z) = x ⬝ᵥ z + u ⬝ᵥ x + v ⬝ᵥ z`. -/
structure PurityPair (n : ℕ) where
  /-- Dual vector `u : PauliVec n` cutting out `tAX = ker (u ⬝ᵥ ·)` (`gZX = (0, u)`). -/
  u : PauliVec n
  /-- Dual vector `v : PauliVec n` cutting out `tAZ = ker (v ⬝ᵥ ·)` (`gXZ = (v, 0)`). -/
  v : PauliVec n
  /-- Non-orthogonality condition `u ⬝ᵥ v = 1`. -/
  huv : u ⬝ᵥ v = 1

/-- Decidable equality on `PurityPair n`. -/
instance instDecidableEqPurityPair (n : ℕ) : DecidableEq (PurityPair n) :=
  fun p q ↦ if h : p.u = q.u ∧ p.v = q.v then
    isTrue (by cases p; cases q; cases h.1; cases h.2; rfl)
  else
    isFalse (fun hpq ↦ h (by subst hpq; exact ⟨rfl, rfl⟩))

/-- Finite enumeration instance for `PurityPair n`. -/
instance instFintypePurityPair (n : ℕ) : Fintype (PurityPair n) :=
  Fintype.ofEquiv { p : PauliVec n × PauliVec n // p.1 ⬝ᵥ p.2 = 1 }
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun p ↦ ⟨(p.u, p.v), p.huv⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

private def xDotMap {n : ℕ} (u : PauliVec n) : SympVec n →ₗ[ZMod 2] ZMod 2 where
  toFun w := u ⬝ᵥ w.1
  map_add' x y := by simp [dotProduct_add]
  map_smul' c x := by simp [dotProduct_smul, smul_eq_mul]

private def zDotMap {n : ℕ} (v : PauliVec n) : SympVec n →ₗ[ZMod 2] ZMod 2 where
  toFun w := v ⬝ᵥ w.2
  map_add' x y := by simp [dotProduct_add]
  map_smul' c x := by simp [dotProduct_smul, smul_eq_mul]

/-- Construct `PurityData n` from a dual-vector pair `(u, v)` with `u ⬝ᵥ v = 1`. -/
def PurityPair.toData {n : ℕ} (hn : 1 ≤ n) (p : PurityPair n) : PurityData n where
  hn := hn
  tAX := LinearMap.ker (xDotMap p.u) ⊓ stdAX n
  tAZ := LinearMap.ker (zDotMap p.v) ⊓ stdAZ n
  htAX_le := inf_le_right
  htAZ_le := inf_le_right
  htAX_dim := by
    let f : stdAX n →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun w ↦ p.u ⬝ᵥ w.1.1
        map_add' := fun x y ↦ by simp [dotProduct_add]
        map_smul' := fun c x ↦ by simp [dotProduct_smul, smul_eq_mul] }
    have hsurj : Function.Surjective f := by
      intro c
      refine ⟨c • ⟨(p.v, 0), (mem_stdAX_iff _).mpr rfl⟩, ?_⟩
      change p.u ⬝ᵥ (c • p.v) = c
      rw [dotProduct_smul, p.huv, smul_eq_mul, mul_one]
    have hrank := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      (isMaxAbelian_stdAX n).finrank] at hrank
    have hker : Module.finrank (ZMod 2) (LinearMap.ker f) =
        Module.finrank (ZMod 2) ↥(LinearMap.ker (xDotMap p.u) ⊓ stdAX n) := by
      let e : LinearMap.ker f ≃ₗ[ZMod 2] ↥(LinearMap.ker (xDotMap p.u) ⊓ stdAX n) :=
        { toFun := fun w ↦ ⟨w.1.1, w.2, w.1.2⟩
          invFun := fun w ↦ ⟨⟨w.1, w.2.2⟩, w.2.1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      exact e.finrank_eq
    rw [← hker]; omega
  htAZ_dim := by
    let f : stdAZ n →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun w ↦ p.v ⬝ᵥ w.1.2
        map_add' := fun x y ↦ by simp [dotProduct_add]
        map_smul' := fun c x ↦ by simp [dotProduct_smul, smul_eq_mul] }
    have hsurj : Function.Surjective f := by
      intro c
      refine ⟨c • ⟨(0, p.u), (mem_stdAZ_iff _).mpr rfl⟩, ?_⟩
      change p.v ⬝ᵥ (c • p.u) = c
      rw [dotProduct_smul, dotProduct_comm, p.huv, smul_eq_mul, mul_one]
    have hrank := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      (isMaxAbelian_stdAZ n).finrank] at hrank
    have hker : Module.finrank (ZMod 2) (LinearMap.ker f) =
        Module.finrank (ZMod 2) ↥(LinearMap.ker (zDotMap p.v) ⊓ stdAZ n) := by
      let e : LinearMap.ker f ≃ₗ[ZMod 2] ↥(LinearMap.ker (zDotMap p.v) ⊓ stdAZ n) :=
        { toFun := fun w ↦ ⟨w.1.1, w.2, w.1.2⟩
          invFun := fun w ↦ ⟨⟨w.1, w.2.2⟩, w.2.1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      exact e.finrank_eq
    rw [← hker]; omega
  gXZ := (p.v, 0)
  gZX := (0, p.u)
  hgXZ_mem := (mem_stdAX_iff _).mpr rfl
  hgZX_mem := (mem_stdAZ_iff _).mpr rfl
  hgXZ_not_mem := fun h ↦ by
    have h0 : p.u ⬝ᵥ p.v = 0 := (Submodule.mem_inf.mp h).1
    rw [p.huv] at h0; exact one_ne_zero h0
  hgZX_not_mem := fun h ↦ by
    have h0 : p.v ⬝ᵥ p.u = 0 := (Submodule.mem_inf.mp h).1
    rw [dotProduct_comm, p.huv] at h0; exact one_ne_zero h0
  hgXZ_comm := fun z hz ↦ by
    have hzA : z.1 = 0 := (mem_stdAZ_iff z).mp (Submodule.mem_inf.mp hz).2
    have hzv : p.v ⬝ᵥ z.2 = 0 := (Submodule.mem_inf.mp hz).1
    simp [sympOmega_def, hzA, hzv]
  hgZX_comm := fun x hx ↦ by
    have hxA : x.2 = 0 := (mem_stdAX_iff x).mp (Submodule.mem_inf.mp hx).2
    have hxu : p.u ⬝ᵥ x.1 = 0 := (Submodule.mem_inf.mp hx).1
    simp [sympOmega_def, hxA, hxu, dotProduct_comm]

theorem PurityPair.phiZeroOne_toData {n : ℕ} (hn : 1 ≤ n) (p : PurityPair n) (w : SympVec n) :
    (p.toData hn).toGen.phiZeroOne w = w.1 ⬝ᵥ w.2 + p.u ⬝ᵥ w.1 + p.v ⬝ᵥ w.2 := by
  set d := (p.toData hn).toGen
  set c₁ := p.u ⬝ᵥ w.1
  set c₂ := p.v ⬝ᵥ w.2
  set ta : SympVec n := (w.1 - c₁ • p.v, 0)
  set tb : SympVec n := (0, w.2 - c₂ • p.u)
  have hta : ta ∈ d.tA := by
    refine Submodule.mem_inf.mpr ⟨?_, (mem_stdAX_iff _).mpr rfl⟩
    change p.u ⬝ᵥ (w.1 - c₁ • p.v) = 0
    rw [dotProduct_sub, dotProduct_smul, p.huv, smul_eq_mul, mul_one]
    exact sub_self c₁
  have htb : tb ∈ d.tB := by
    refine Submodule.mem_inf.mpr ⟨?_, (mem_stdAZ_iff _).mpr rfl⟩
    change p.v ⬝ᵥ (w.2 - c₂ • p.u) = 0
    rw [dotProduct_sub, dotProduct_smul, dotProduct_comm p.v p.u, p.huv, smul_eq_mul, mul_one]
    exact sub_self c₂
  have hda : d.a = (p.v, 0) := rfl
  have hdb : d.b = (0, p.u) := rfl
  have hw : (c₁ • d.a + ta) + (c₂ • d.b + tb) = w := by
    ext i <;> simp [hda, hdb, ta, tb]
  conv_lhs => rw [← hw]
  rw [d.phiZeroOne_decomp hta htb]
  have hca : (c₁ • d.a + ta).1 = w.1 ∧ (c₁ • d.a + ta).2 = 0 := by
    constructor <;> simp [hda, ta]
  have hcb : (c₂ • d.b + tb).1 = 0 ∧ (c₂ • d.b + tb).2 = w.2 := by
    constructor <;> simp [hdb, tb]
  simp only [sympOmega_def, hca.1, hca.2, hcb.1, hcb.2, zero_dotProduct, add_zero]

end Papers.arxiv_2607_24987
