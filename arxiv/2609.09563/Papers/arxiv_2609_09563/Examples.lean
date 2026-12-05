module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shirin Alimirzaei, Dave Witte Morris,
   "Isomorphisms of abelian Cayley graphs with their natural edge-colouring", arXiv:2609.09563v1,
   https://arxiv.org/abs/2609.09563v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2609_09563.Defs

import Mathlib.Tactic.Abel
import Papers.arxiv_2609_09563.AbelianStructure
import Papers.arxiv_2609_09563.Characterization
import Papers.arxiv_2609_09563.Preliminaries

/-!
# Examples, Counterexamples, and Non-Vacuity Benchmarks for CCA Abelian Cayley Graphs

This module constructs concrete examples, counterexamples documenting statement subtleties, and
intended-domain non-vacuity benchmarks for chromatic isomorphisms and CCA rigidity of abelian
Cayley graphs:

* **Non-abelian dihedral counterexample**: `SimpleGraph.isEmpty_mulEquiv_dihedralGroup` and
  `SimpleGraph.isEmpty_addEquiv_additive_dihedralGroup` prove that
  $\mathbb{Z}_n \times \mathbb{Z}_2$ is not isomorphic to the dihedral group $D_{2n}$ for
  $n \ge 3$, while `SimpleGraph.dihedralCayleyIso` and
  `SimpleGraph.isAddMulChromaticIso_dihedralCayleyIso` exhibit an explicit chromatic graph
  isomorphism between $\mathrm{Cay}(\mathbb{Z}_n \times \mathbb{Z}_2; \{\pm (1, 0), (0, 1)\})$ and
  $\mathrm{Cay}(D_{2n}; \{r^{\pm 1}, sr_0\})$.
* **Weak vs. chromatic isomorphism counterexamples**: `SimpleGraph.weakChromIso_fin_counterexample`
  exhibits a concrete graph isomorphism from
  $\mathrm{Cay}(\mathbb{Z}_2 \times \mathbb{Z}_2; \{(1, 0), (0, 1)\})$ to
  $\mathrm{Cay}(\mathbb{Z}_4; \{1, 3\})$ satisfying `SimpleGraph.IsWeakChromaticIso` and
  $\pi^\varphi_h(s) \in \{\pm \pi^\varphi_g(s)\}$ everywhere while failing
  `SimpleGraph.IsChromaticIso`, and `SimpleGraph.weakChromIso_infinite_counterexample` exhibits a
  single-graph infinite-generating-set strongly CCA witness on
  $(\mathbb{N} \to_0 \mathbb{Z}_2) \times (\mathbb{N} \to_0 \mathbb{Z}_4)$ admitting a
  non-affine weak chromatic automorphism that is not chromatic.
* **Quotient-inclusion and symmetry counterexamples**:
  `SimpleGraph.abelianStructure_erratum_counterexample` exhibits a connected symmetric Cayley graph
  on $\mathbb{Z}_8 \times \mathbb{Z}_2 \times \mathbb{Z}_2$ with an order-$4$ generator
  $s = (2, 0, 0)$ such that $|G : \langle T(S, 2s) \rangle| > 2$ yet
  $s \in \langle T(S, 2s) \rangle$, and
  `SimpleGraph.abelianStructure_converse_symm_counterexample` shows that $H \cup \{s, t\}$ fails
  symmetry $-S = S$ in both structural cases.
* **Intended-domain non-vacuity and sharpness benchmarks**:
  `SimpleGraph.zmod4_prod_zmod2_not_isCCA_witness`,
  `SimpleGraph.zmod3_prod_zmod2_isCCA_witness`,
  `SimpleGraph.int_prod_zmod4_prod_zmod2_not_isCCA`,
  `SimpleGraph.int_prod_zmod2_all_isCCA`, and
  `SimpleGraph.finsupp_zmod2_prod_zmod4_prod_zmod2_not_isCCA`.

## Main declarations

* `SimpleGraph.isEmpty_mulEquiv_dihedralGroup`,
  `SimpleGraph.isEmpty_addEquiv_additive_dihedralGroup`
* `SimpleGraph.dihedralCayleyIso`, `SimpleGraph.dihedralCayleyIso_apply`,
  `SimpleGraph.dihedralCayleyIso_symm_r`, `SimpleGraph.dihedralCayleyIso_symm_sr`
* `SimpleGraph.isAddMulChromaticIso_dihedralCayleyIso`
* `SimpleGraph.weakChromIso_fin_counterexample`
* `SimpleGraph.weakChromIso_infinite_counterexample`
* `SimpleGraph.abelianStructure_erratum_counterexample`
* `SimpleGraph.abelianStructure_converse_symm_counterexample`
* `SimpleGraph.zmod4_prod_zmod2_not_isCCA_witness`, `SimpleGraph.zmod3_prod_zmod2_isCCA_witness`
* `SimpleGraph.int_prod_zmod4_prod_zmod2_not_isCCA`, `SimpleGraph.int_prod_zmod2_all_isCCA`
* `SimpleGraph.finsupp_zmod2_prod_zmod4_prod_zmod2_not_isCCA`

## Source correspondence

Corresponds to Section 1 (Remark 1.4 `\label{NotSameGroup}`, Corollary 1.3
`\label{ChromIsoImpliesGIso}`, Corollary 1.8 `\label{AllIsoAff}`, Corollary 1.9
`\label{2genAbelNotCCA}`, Corollary 1.10 `\label{CCAiffFG}`) and Section 3 (Corollary 3.3
`\label{CCAIffOplus}`) of Shirin Alimirzaei and Dave Witte Morris,
*Isomorphisms of abelian Cayley graphs with their natural edge-colouring* (`arXiv:2609.09563`).
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2609_09563

open SimpleGraph

section Helpers

private lemma zmod2_eq_zero_or_one (j : ZMod 2) : j = 0 ∨ j = 1 := by
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod4_eq_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma addOrderOf_eq_four_of_nsmul {G : Type*} [AddGroup G] {x : G}
    (h4 : 4 • x = 0) (h2 : 2 • x ≠ 0) : addOrderOf x = 4 := by
  have hdvd4 : addOrderOf x ∣ 4 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h4
  have hndvd2 : ¬ addOrderOf x ∣ 2 := fun h ↦ h2 (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  have hpos : 0 < addOrderOf x := Nat.pos_of_dvd_of_pos hdvd4 (by decide)
  have hle : addOrderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
  have hcases : addOrderOf x = 1 ∨ addOrderOf x = 2 ∨ addOrderOf x = 3 ∨ addOrderOf x = 4 := by
    omega
  rcases hcases with h | h | h | h
  · rw [h] at hndvd2; exact absurd (one_dvd 2) hndvd2
  · rw [h] at hndvd2; exact absurd dvd_rfl hndvd2
  · exfalso; rw [h] at hdvd4; revert hdvd4; decide
  · exact h

private lemma addOrderOf_eq_two_of_nsmul {G : Type*} [AddGroup G] {x : G}
    (h2 : 2 • x = 0) (hne : x ≠ 0) : addOrderOf x = 2 := by
  have hdvd2 : addOrderOf x ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2
  have hpos : 0 < addOrderOf x := Nat.pos_of_dvd_of_pos hdvd2 (by decide)
  have hle : addOrderOf x ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
  have hne1 : addOrderOf x ≠ 1 := fun h1 ↦ hne <| by
    have h0 := addOrderOf_nsmul_eq_zero x
    rwa [h1, one_nsmul] at h0
  omega

private lemma exists_inl_split_addEquiv (A B : Type*) [AddCommGroup A] [AddCommGroup B] :
    ∃ H : AddSubgroup (A × B), Nonempty (A × B ≃+ H × B) := by
  let ι : A →+ A × B := AddMonoidHom.inl A B
  have hι_inj : Function.Injective ι := fun _ _ h ↦ congrArg Prod.fst h
  let H : AddSubgroup (A × B) := ι.range
  let eH : A ≃+ H := AddEquiv.ofBijective ι.rangeRestrict
    ⟨fun _ _ h ↦ hι_inj (congrArg Subtype.val h), fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
  exact ⟨H, ⟨eH.prodCongr (AddEquiv.refl B)⟩⟩

private def fourCycleEquiv : ZMod 2 × ZMod 2 ≃ ZMod 4 where
  toFun p := if p.1 = 0 then (if p.2 = 0 then 0 else 3) else (if p.2 = 0 then 1 else 2)
  invFun x := if x = 0 then (0, 0) else if x = 1 then (1, 0) else if x = 2 then (1, 1) else (0, 1)
  left_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  right_inv x := by fin_cases x <;> rfl

private lemma zero_notMem_range_add_two : (0 : ℕ) ∉ Set.range (· + 2) := by
  rintro ⟨x, hx⟩; dsimp only at hx; omega

private lemma one_notMem_range_add_two : (1 : ℕ) ∉ Set.range (· + 2) := by
  rintro ⟨x, hx⟩; dsimp only at hx; omega

private lemma zero_notMem_range_add_one : (0 : ℕ) ∉ Set.range (· + 1) := by
  rintro ⟨x, hx⟩; dsimp only at hx; omega

end Helpers

section DihedralRemark

private lemma zmod_one_ne_zero {n : ℕ} (hn : 3 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h
  have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h)
  have hle : n ≤ 1 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma zmod_one_ne_neg_one {n : ℕ} (hn : 3 ≤ n) : (1 : ZMod n) ≠ -1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_ofNat, ← one_add_one_eq_two]
    exact add_eq_zero_iff_eq_neg.mpr h
  have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h2
  have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma dihedral_S1_neg (n : ℕ) :
    -({(1, 0), (-1, 0), (0, 1)} : Set (ZMod n × ZMod 2)) = {(1, 0), (-1, 0), (0, 1)} := by
  rw [neg_eq_self_iff_forall_neg_mem]
  intro s hs
  have hn0 : -(0 : ZMod 2) = 0 := by decide
  have hn1 : -(1 : ZMod 2) = 1 := by decide
  rcases hs with rfl | rfl | rfl
  · exact Or.inr (Or.inl (Prod.ext rfl hn0))
  · exact Or.inl (Prod.ext (neg_neg 1) hn0)
  · exact Or.inr (Or.inr (Prod.ext neg_zero hn1))

private lemma dihedral_S2_inv (n : ℕ) :
    ({DihedralGroup.r 1, DihedralGroup.r (-1), DihedralGroup.sr 0} : Set (DihedralGroup n))⁻¹ =
      {DihedralGroup.r 1, DihedralGroup.r (-1), DihedralGroup.sr 0} := by
  ext x
  simp only [Set.mem_inv, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h | h)
    · exact Or.inr (Or.inl (by simpa [DihedralGroup.inv_r] using congrArg Inv.inv h))
    · exact Or.inl (by simpa [DihedralGroup.inv_r] using congrArg Inv.inv h)
    · exact Or.inr (Or.inr (by simpa [DihedralGroup.inv_sr] using congrArg Inv.inv h))
  · rintro (rfl | rfl | rfl) <;> simp

private lemma dihedral_S1_zero_notMem {n : ℕ} (hn : 3 ≤ n) :
    (0 : ZMod n × ZMod 2) ∉ ({(1, 0), (-1, 0), (0, 1)} : Set (ZMod n × ZMod 2)) := by
  have h10 := zmod_one_ne_zero hn
  have h10_2 : (1 : ZMod 2) ≠ 0 := by decide
  rintro (h | h | h)
  · exact h10 (congrArg Prod.fst h).symm
  · exact h10 (neg_eq_zero.mp (congrArg Prod.fst h).symm)
  · exact h10_2 (congrArg Prod.snd h).symm

private lemma dihedral_S2_one_notMem {n : ℕ} (hn : 3 ≤ n) :
    (1 : DihedralGroup n) ∉
      ({DihedralGroup.r 1, DihedralGroup.r (-1), DihedralGroup.sr 0} : Set (DihedralGroup n)) := by
  have h10 := zmod_one_ne_zero hn
  rintro (h | h | h)
  · exact h10 (DihedralGroup.r.inj h).symm
  · exact h10 (neg_eq_zero.mp (DihedralGroup.r.inj h).symm)
  · change DihedralGroup.r 0 = DihedralGroup.sr 0 at h
    cases h

private lemma dihedralFwd_step_mem {n : ℕ} {u s : ZMod n × ZMod 2}
    (hs : s ∈ ({(1, 0), (-1, 0), (0, 1)} : Set (ZMod n × ZMod 2))) :
    let fwd : ZMod n × ZMod 2 → DihedralGroup n := fun p ↦
      if p.2 = 0 then DihedralGroup.r p.1 else DihedralGroup.sr (-p.1);
    (fwd u)⁻¹ * fwd (u + s) ∈
      ({DihedralGroup.r 1, DihedralGroup.r (-1), DihedralGroup.sr 0} : Set (DihedralGroup n)) := by
  intro fwd
  rcases u with ⟨i, j⟩
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one j with rfl | rfl <;> rcases hs with rfl | rfl | rfl
  · simp [fwd]
  · simp [fwd]
  · simp [fwd, h10]
  · refine Or.inr (Or.inl ?_); simp [fwd, h10, sub_eq_add_neg, add_assoc]
  · refine Or.inl ?_; simp [fwd, h10, sub_eq_add_neg, add_assoc]
  · refine Or.inr (Or.inr ?_); simp [fwd, h10, h11]

private lemma dihedralBwd_step_mem {n : ℕ} {u : ZMod n × ZMod 2} {t : DihedralGroup n}
    (ht : t ∈ ({DihedralGroup.r 1, DihedralGroup.r (-1), DihedralGroup.sr 0} :
      Set (DihedralGroup n))) :
    let fwd : ZMod n × ZMod 2 → DihedralGroup n := fun p ↦
      if p.2 = 0 then DihedralGroup.r p.1 else DihedralGroup.sr (-p.1);
    let bwd : DihedralGroup n → ZMod n × ZMod 2
      | DihedralGroup.r i => (i, 0)
      | DihedralGroup.sr i => (-i, 1);
    -u + bwd (fwd u * t) ∈ ({(1, 0), (-1, 0), (0, 1)} : Set (ZMod n × ZMod 2)) := by
  intro fwd bwd
  rcases u with ⟨i, j⟩
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one j with rfl | rfl <;> rcases ht with rfl | rfl | rfl
  · simp [fwd, bwd]
  · simp [fwd, bwd]
  · simp [fwd, bwd]
  · refine Or.inr (Or.inl ?_)
    dsimp only [fwd]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h10), DihedralGroup.sr_mul_r]
    dsimp only [bwd]; ext <;> simp [add_comm, h11]
  · refine Or.inl ?_
    dsimp only [fwd]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h10), DihedralGroup.sr_mul_r]
    dsimp only [bwd]; ext <;> simp [add_comm, h11]
  · refine Or.inr (Or.inr ?_)
    dsimp only [fwd]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h10), DihedralGroup.sr_mul_sr]
    dsimp only [bwd]; ext <;> simp

/-- For every `n ≥ 3`, `Multiplicative (ZMod n × ZMod 2)` is not isomorphic as a group to
`DihedralGroup n`. -/
theorem isEmpty_mulEquiv_dihedralGroup (n : ℕ) (hn : 3 ≤ n) :
    IsEmpty (Multiplicative (ZMod n × ZMod 2) ≃* DihedralGroup n) := by
  refine ⟨fun e ↦ DihedralGroup.not_commutative (n := n) (by omega) (by omega) ⟨⟨fun x y ↦ ?_⟩⟩⟩
  calc
    x * y = e (e.symm x * e.symm y) := by simp
    _ = e (e.symm y * e.symm x) := by rw [mul_comm]
    _ = y * x := by simp

/-- For every `n ≥ 3`, `ZMod n × ZMod 2` is not isomorphic as an additive group to
`Additive (DihedralGroup n)`. -/
theorem isEmpty_addEquiv_additive_dihedralGroup (n : ℕ) (hn : 3 ≤ n) :
    IsEmpty (ZMod n × ZMod 2 ≃+ Additive (DihedralGroup n)) := by
  refine ⟨fun e ↦ DihedralGroup.not_commutative (n := n) (by omega) (by omega) ⟨⟨fun x y ↦ ?_⟩⟩⟩
  have hcomm : Additive.ofMul x + Additive.ofMul y = Additive.ofMul y + Additive.ofMul x := by
    calc
      Additive.ofMul x + Additive.ofMul y
          = e (e.symm (Additive.ofMul x) + e.symm (Additive.ofMul y)) := by simp
      _ = e (e.symm (Additive.ofMul y) + e.symm (Additive.ofMul x)) := by rw [add_comm]
      _ = Additive.ofMul y + Additive.ofMul x := by simp
  exact Additive.ofMul.injective hcomm

/-- Explicit graph isomorphism from the Cayley graph of `ZMod n × ZMod 2` with generators
`{(1, 0), (-1, 0), (0, 1)}` onto the Cayley graph of `DihedralGroup n` with generators
`{r 1, r (-1), sr 0}` for all `n ≥ 3`. -/
def dihedralCayleyIso (n : ℕ) (hn : 3 ≤ n) :
    addCayley ({(1, 0), (-1, 0), (0, 1)} : Set (ZMod n × ZMod 2)) ≃g
      mulCayley ({DihedralGroup.r 1, DihedralGroup.r (-1), DihedralGroup.sr 0} :
        Set (DihedralGroup n)) where
  toFun p := if p.2 = 0 then DihedralGroup.r p.1 else DihedralGroup.sr (-p.1)
  invFun
    | DihedralGroup.r i => (i, 0)
    | DihedralGroup.sr i => (-i, 1)
  left_inv p := by
    rcases p with ⟨i, j⟩
    rcases zmod2_eq_zero_or_one j with rfl | rfl
    · simp
    · simp [show (1 : ZMod 2) ≠ 0 by decide]
  right_inv x := by
    rcases x with i | i
    · simp
    · simp [show (1 : ZMod 2) ≠ 0 by decide]
  map_rel_iff' {u v} := by
    let S₁ : Set (ZMod n × ZMod 2) := {(1, 0), (-1, 0), (0, 1)}
    let S₂ : Set (DihedralGroup n) := {DihedralGroup.r 1, DihedralGroup.r (-1), DihedralGroup.sr 0}
    let e : ZMod n × ZMod 2 ≃ DihedralGroup n :=
      { toFun := fun p ↦ if p.2 = 0 then DihedralGroup.r p.1 else DihedralGroup.sr (-p.1)
        invFun := fun | DihedralGroup.r i => (i, 0) | DihedralGroup.sr i => (-i, 1)
        left_inv := fun ⟨i, j⟩ ↦ by
          rcases zmod2_eq_zero_or_one j with rfl | rfl
          · simp
          · simp [show (1 : ZMod 2) ≠ 0 by decide]
        right_inv := fun x ↦ by
          rcases x with i | i
          · simp
          · simp [show (1 : ZMod 2) ≠ 0 by decide] }
    have hS₁ : -S₁ = S₁ := dihedral_S1_neg n
    have hS₂ : S₂⁻¹ = S₂ := dihedral_S2_inv n
    have h0 : (0 : ZMod n × ZMod 2) ∉ S₁ := dihedral_S1_zero_notMem hn
    have h1 : (1 : DihedralGroup n) ∉ S₂ := dihedral_S2_one_notMem hn
    change (mulCayley S₂).Adj (e u) (e v) ↔ (addCayley S₁).Adj u v
    rw [addCayley_adj_of_neg_eq hS₁, mulCayley_adj]
    constructor
    · rintro ⟨_, hstep | hstep⟩
      · have hstep' : -u + e.symm (e u * ((e u)⁻¹ * e v)) ∈ S₁ := dihedralBwd_step_mem hstep
        rw [mul_inv_cancel_left, e.symm_apply_apply] at hstep'
        exact ⟨fun huv ↦ h0 (by simpa [huv] using hstep'), hstep'⟩
      · have hmem : ((e v)⁻¹ * e u)⁻¹ ∈ S₂⁻¹ := Set.inv_mem_inv.mpr hstep
        rw [hS₂, mul_inv_rev, inv_inv] at hmem
        have hstep' : -u + e.symm (e u * ((e u)⁻¹ * e v)) ∈ S₁ := dihedralBwd_step_mem hmem
        rw [mul_inv_cancel_left, e.symm_apply_apply] at hstep'
        exact ⟨fun huv ↦ h0 (by simpa [huv] using hstep'), hstep'⟩
    · rintro ⟨_, hs⟩
      have hstep : (e u)⁻¹ * e (u + (-u + v)) ∈ S₂ := dihedralFwd_step_mem hs
      rw [add_neg_cancel_left] at hstep
      exact ⟨fun hxy ↦ h1 (by simpa [hxy] using hstep), Or.inl hstep⟩

/-- Evaluation of `SimpleGraph.dihedralCayleyIso`. -/
@[simp, grind =]
lemma dihedralCayleyIso_apply (n : ℕ) (hn : 3 ≤ n) (p : ZMod n × ZMod 2) :
    dihedralCayleyIso n hn p =
      if p.2 = 0 then DihedralGroup.r p.1 else DihedralGroup.sr (-p.1) := rfl

/-- Inverse evaluation of `SimpleGraph.dihedralCayleyIso` on rotations `DihedralGroup.r i`. -/
@[simp, grind =]
lemma dihedralCayleyIso_symm_r (n : ℕ) (hn : 3 ≤ n) (i : ZMod n) :
    (dihedralCayleyIso n hn).symm (DihedralGroup.r i) = (i, 0) := rfl

/-- Inverse evaluation of `SimpleGraph.dihedralCayleyIso` on reflections `DihedralGroup.sr i`. -/
@[simp, grind =]
lemma dihedralCayleyIso_symm_sr (n : ℕ) (hn : 3 ≤ n) (i : ZMod n) :
    (dihedralCayleyIso n hn).symm (DihedralGroup.sr i) = (-i, 1) := rfl

/-- For every `n ≥ 3`, the Cayley graphs of `ZMod n × ZMod 2` and `DihedralGroup n` in
`SimpleGraph.dihedralCayleyIso` are connected, symmetric, and chromatically isomorphic. -/
theorem isAddMulChromaticIso_dihedralCayleyIso (n : ℕ) (hn : 3 ≤ n) :
    let S₁ : Set (ZMod n × ZMod 2) := {(1, 0), (-1, 0), (0, 1)};
    let S₂ : Set (DihedralGroup n) :=
      {DihedralGroup.r 1, DihedralGroup.r (-1), DihedralGroup.sr 0};
    -S₁ = S₁ ∧ S₂⁻¹ = S₂ ∧ (addCayley S₁).Connected ∧ (mulCayley S₂).Connected ∧
      IsAddMulChromaticIso S₁ S₂ (dihedralCayleyIso n hn) := by
  let S₁ : Set (ZMod n × ZMod 2) := {(1, 0), (-1, 0), (0, 1)}
  let S₂ : Set (DihedralGroup n) := {DihedralGroup.r 1, DihedralGroup.r (-1), DihedralGroup.sr 0}
  have hS₁ : -S₁ = S₁ := dihedral_S1_neg n
  have hS₂ : S₂⁻¹ = S₂ := dihedral_S2_inv n
  let _ : NeZero n := ⟨by omega⟩
  have hc₁ : (addCayley S₁).Connected := by
    rw [addCayley_connected_iff, eq_top_iff]
    rintro ⟨i, j⟩ _
    have h10 : ((1 : ZMod n), (0 : ZMod 2)) ∈ AddSubgroup.closure S₁ :=
      AddSubgroup.subset_closure (Or.inl rfl)
    have h01 : ((0 : ZMod n), (1 : ZMod 2)) ∈ AddSubgroup.closure S₁ :=
      AddSubgroup.subset_closure (Or.inr (Or.inr rfl))
    have hij : (i, j) = i.val • ((1 : ZMod n), (0 : ZMod 2)) +
        j.val • ((0 : ZMod n), (1 : ZMod 2)) := by ext <;> simp
    rw [hij]
    exact (AddSubgroup.closure S₁).add_mem
      ((AddSubgroup.closure S₁).nsmul_mem h10 i.val)
      ((AddSubgroup.closure S₁).nsmul_mem h01 j.val)
  have hc₂ : (mulCayley S₂).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨w⟩ := hc₁.preconnected ((dihedralCayleyIso n hn).symm u)
      ((dihedralCayleyIso n hn).symm v)
    exact ⟨by simpa using w.map (dihedralCayleyIso n hn).toHom⟩
  have h1n1 : (1 : ZMod n) ≠ -1 := zmod_one_ne_neg_one hn
  have h10_2 : (1 : ZMod 2) ≠ 0 := by decide
  have hr_ne : DihedralGroup.r (1 : ZMod n) ≠ DihedralGroup.r (-1) := fun h ↦
    h1n1 (DihedralGroup.r.inj h)
  have hne_10 : ((-1 : ZMod n), (0 : ZMod 2)) ≠ (1, 0) := fun h ↦
    h1n1 (congrArg Prod.fst h).symm
  have hne_01a : ((0 : ZMod n), (1 : ZMod 2)) ≠ (1, 0) := fun h ↦ h10_2 (congrArg Prod.snd h)
  have hne_01b : ((0 : ZMod n), (1 : ZMod 2)) ≠ (-1, 0) := fun h ↦ h10_2 (congrArg Prod.snd h)
  let πFun : S₁ → S₂ := fun s ↦
    if s.1 = (1, 0) then ⟨DihedralGroup.r 1, Or.inl rfl⟩
    else if s.1 = (-1, 0) then ⟨DihedralGroup.r (-1), Or.inr (Or.inl rfl)⟩
    else ⟨DihedralGroup.sr 0, Or.inr (Or.inr rfl)⟩
  let πInv : S₂ → S₁ := fun t ↦
    if t.1 = DihedralGroup.r 1 then ⟨(1, 0), Or.inl rfl⟩
    else if t.1 = DihedralGroup.r (-1) then ⟨(-1, 0), Or.inr (Or.inl rfl)⟩
    else ⟨(0, 1), Or.inr (Or.inr rfl)⟩
  let π : S₁ ≃ S₂ :=
    { toFun := πFun
      invFun := πInv
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        rcases hx with rfl | rfl | rfl
        · simp [πFun, πInv]
        · simp [πFun, πInv, hne_10, hr_ne.symm]
        · simp [πFun, πInv, hne_01a, hne_01b]
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
        rcases hy with rfl | rfl | rfl
        · simp [πFun, πInv]
        · simp [πFun, πInv, hr_ne.symm, hne_10]
        · simp [πFun, πInv, h10_2] }
  refine ⟨hS₁, hS₂, hc₁, hc₂, isAddMulChromaticIso_iff.mpr ⟨π, ?_, ?_⟩⟩
  · rintro ⟨x, hx⟩ hx_neg
    have hn0 : -(0 : ZMod 2) = 0 := by decide
    have hn1 : -(1 : ZMod 2) = 1 := by decide
    rcases hx with rfl | rfl | rfl
    · have hneg : -((1 : ZMod n), (0 : ZMod 2)) = (-1, 0) := Prod.ext rfl hn0
      simp [π, πFun, hneg, hne_10]
    · have hneg : -((-1 : ZMod n), (0 : ZMod 2)) = (1, 0) := Prod.ext (neg_neg 1) hn0
      simp [π, πFun, hneg, hne_10]
    · have hneg : -((0 : ZMod n), (1 : ZMod 2)) = (0, 1) := Prod.ext neg_zero hn1
      simp [π, πFun, hneg, hne_01a, hne_01b]
  · rintro ⟨i, j⟩ ⟨x, hx⟩
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod2_eq_zero_or_one j with rfl | rfl <;> rcases hx with rfl | rfl | rfl
    · left; simp [π, πFun]
    · left; simp [π, πFun, hne_10]
    · left; simp [π, πFun, hne_01a, hne_01b, h10_2]
    · right; simp [π, πFun, h10_2, add_comm]
    · right; simp [π, πFun, hne_10, h10_2, add_comm]
    · left; simp [π, πFun, hne_01a, hne_01b, h10_2, h11, add_comm]

end DihedralRemark

section ErrataCounterexamples

private lemma fourCycleEquiv_step_10 (g : ZMod 2 × ZMod 2) :
    fourCycleEquiv (g + (1, 0)) - fourCycleEquiv g = 1 ∨
      fourCycleEquiv (g + (1, 0)) - fourCycleEquiv g = -1 := by
  rcases g with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

private lemma fourCycleEquiv_step_01 (g : ZMod 2 × ZMod 2) :
    fourCycleEquiv (g + (0, 1)) - fourCycleEquiv g = 3 ∨
      fourCycleEquiv (g + (0, 1)) - fourCycleEquiv g = -3 := by
  rcases g with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

private lemma fourCycleEquiv_symm_step (x : ZMod 4) {t : ZMod 4}
    (ht : t ∈ ({1, 3} : Set (ZMod 4))) :
    -fourCycleEquiv.symm x + fourCycleEquiv.symm (x + t) ∈
      ({(1, 0), (0, 1)} : Set (ZMod 2 × ZMod 2)) := by
  rcases ht with rfl | rfl <;> fin_cases x <;> decide

/-- Finite counterexample distinguishing `SimpleGraph.IsWeakChromaticIso` (and the step-vector
condition `cayleyStepFun φ h s ∈ {± cayleyStepFun φ g s}`) from `SimpleGraph.IsChromaticIso`:
the cyclic-shift bijection from `Cay(ZMod 2 × ZMod 2; {(1, 0), (0, 1)})` to
`Cay(ZMod 4; {1, 3})` is a weak chromatic isomorphism between connected symmetric Cayley graphs
satisfying `cayleyStepFun φ h s = ± cayleyStepFun φ g s` everywhere, yet is not a chromatic
isomorphism because it maps an order-`2` generator to an element of order `4` (and the underlying
groups are not isomorphic). -/
theorem weakChromIso_fin_counterexample :
    let S₁ : Set (ZMod 2 × ZMod 2) := {(1, 0), (0, 1)};
    let S₂ : Set (ZMod 4) := {1, 3};
    ∃ φ : addCayley S₁ ≃g addCayley S₂,
      -S₁ = S₁ ∧ -S₂ = S₂ ∧
      (0 : ZMod 2 × ZMod 2) ∉ S₁ ∧ (0 : ZMod 4) ∉ S₂ ∧
      (addCayley S₁).Connected ∧ (addCayley S₂).Connected ∧
      IsWeakChromaticIso S₁ S₂ φ ∧
      (∀ g h : ZMod 2 × ZMod 2, ∀ s ∈ S₁,
        cayleyStepFun φ h s = cayleyStepFun φ g s ∨
        cayleyStepFun φ h s = -cayleyStepFun φ g s) ∧
      ¬ IsChromaticIso S₁ S₂ φ ∧
      addOrderOf (cayleyStepFun φ (0, 0) (1, 0)) = 4 ∧
      addOrderOf ((1, 0) : ZMod 2 × ZMod 2) = 2 ∧
      IsEmpty (ZMod 2 × ZMod 2 ≃+ ZMod 4) := by
  let S₁ : Set (ZMod 2 × ZMod 2) := {(1, 0), (0, 1)}
  let S₂ : Set (ZMod 4) := {1, 3}
  have hS₁ : -S₁ = S₁ := by
    rw [neg_eq_self_iff_forall_neg_mem]
    rintro ⟨a, b⟩ (h | h) <;> rw [h] <;> decide
  have hS₂ : -S₂ = S₂ := by
    rw [neg_eq_self_iff_forall_neg_mem]
    rintro x (rfl | rfl) <;> decide
  have h0₁ : (0 : ZMod 2 × ZMod 2) ∉ S₁ := by decide
  have h0₂ : (0 : ZMod 4) ∉ S₂ := by decide
  have hc₁ : (addCayley S₁).Connected := by
    rw [addCayley_connected_iff, eq_top_iff]
    rintro ⟨a, b⟩ _
    have h10 : ((1 : ZMod 2), (0 : ZMod 2)) ∈ AddSubgroup.closure S₁ :=
      AddSubgroup.subset_closure (Or.inl rfl)
    have h01 : ((0 : ZMod 2), (1 : ZMod 2)) ∈ AddSubgroup.closure S₁ :=
      AddSubgroup.subset_closure (Or.inr rfl)
    fin_cases a <;> fin_cases b
    · exact (AddSubgroup.closure S₁).zero_mem
    · exact h01
    · exact h10
    · exact (AddSubgroup.closure S₁).add_mem h10 h01
  have hc₂ : (addCayley S₂).Connected := by
    rw [addCayley_connected_iff, eq_top_iff]
    intro x _
    have h1 : (1 : ZMod 4) ∈ AddSubgroup.closure S₂ := AddSubgroup.subset_closure (Or.inl rfl)
    simpa using (AddSubgroup.closure S₂).nsmul_mem h1 x.val
  let φ : addCayley S₁ ≃g addCayley S₂ :=
    { toEquiv := fourCycleEquiv
      map_rel_iff' := fun {u v} ↦ by
        rw [addCayley_adj_of_neg_eq hS₁, addCayley_adj_of_neg_eq hS₂]
        constructor
        · rintro ⟨hxy, ht⟩
          refine ⟨fun huv ↦ hxy (congrArg fourCycleEquiv huv), ?_⟩
          have hv : v = fourCycleEquiv.symm (fourCycleEquiv u +
              (-fourCycleEquiv u + fourCycleEquiv v)) := by
            rw [add_neg_cancel_left, fourCycleEquiv.symm_apply_apply]
          rw [hv]
          simpa [S₁] using fourCycleEquiv_symm_step (fourCycleEquiv u) ht
        · rintro ⟨huv, hs⟩
          refine ⟨fun hxy ↦ huv (fourCycleEquiv.injective hxy), ?_⟩
          have hv : v = u + (-u + v) := (add_neg_cancel_left u v).symm
          rw [hv, neg_add_eq_sub]
          rcases hs with h10 | h01
          · rw [h10]
            rcases fourCycleEquiv_step_10 u with h | h <;> rw [h]
            · exact Or.inl rfl
            · exact Or.inr (by decide)
          · rw [h01]
            rcases fourCycleEquiv_step_01 u with h | h <;> rw [h]
            · exact Or.inr rfl
            · exact Or.inl (by decide) }
  have hstep_pm : ∀ g h : ZMod 2 × ZMod 2, ∀ s ∈ S₁,
      cayleyStepFun φ h s = cayleyStepFun φ g s ∨
      cayleyStepFun φ h s = -cayleyStepFun φ g s := by
    intro g h s hs
    simp only [cayleyStepFun_eq_sub]
    change fourCycleEquiv (h + s) - fourCycleEquiv h =
        fourCycleEquiv (g + s) - fourCycleEquiv g ∨
      fourCycleEquiv (h + s) - fourCycleEquiv h =
        -(fourCycleEquiv (g + s) - fourCycleEquiv g)
    rcases hs with rfl | rfl
    · rcases fourCycleEquiv_step_10 g with hg | hg <;>
        rcases fourCycleEquiv_step_10 h with hh | hh
      · exact Or.inl (hh.trans hg.symm)
      · exact Or.inr (by rw [hh, hg])
      · exact Or.inr (by rw [hh, hg, neg_neg])
      · exact Or.inl (hh.trans hg.symm)
    · rcases fourCycleEquiv_step_01 g with hg | hg <;>
        rcases fourCycleEquiv_step_01 h with hh | hh
      · exact Or.inl (hh.trans hg.symm)
      · exact Or.inr (by rw [hh, hg])
      · exact Or.inr (by rw [hh, hg, neg_neg])
      · exact Or.inl (hh.trans hg.symm)
  have hweak : IsWeakChromaticIso S₁ S₂ φ :=
    (isWeakChromaticIso_iff_cayleyStepFun hS₁ hS₂ (by simp [h0₁, h0₂]) φ).mpr hstep_pm
  have hord_step : addOrderOf (cayleyStepFun φ (0, 0) (1, 0)) = 4 := by
    have hval : cayleyStepFun φ (0, 0) (1, 0) = (1 : ZMod 4) := by
      rw [cayleyStepFun_def]
      change -fourCycleEquiv (0, 0) + fourCycleEquiv ((0, 0) + (1, 0)) = 1
      decide
    rw [hval, ZMod.addOrderOf_one 4]
  have hord_10 : addOrderOf ((1, 0) : ZMod 2 × ZMod 2) = 2 :=
    addOrderOf_eq_two_of_nsmul (by decide) (by decide)
  have hnot_chrom : ¬ IsChromaticIso S₁ S₂ φ := by
    intro hchrom
    have heq := hchrom.addOrderOf_cayleyStepFun hS₁ hS₂ (0, 0) (Or.inl rfl)
    rw [hord_step, hord_10] at heq
    exact absurd heq (by decide)
  have hempty : IsEmpty (ZMod 2 × ZMod 2 ≃+ ZMod 4) := by
    refine ⟨fun e ↦ ?_⟩
    have h2 : ∀ x : ZMod 2 × ZMod 2, 2 • x = 0 := by decide
    have h1 : 2 • (1 : ZMod 4) = 0 := by
      have he := congrArg e (h2 (e.symm 1))
      rw [map_nsmul, e.apply_symm_apply, map_zero] at he
      exact he
    revert h1; decide
  exact ⟨φ, hS₁, hS₂, h0₁, h0₂, hc₁, hc₂, hweak, hstep_pm, hnot_chrom, hord_step, hord_10, hempty⟩

private abbrev infG := (ℕ →₀ ZMod 2) × (ℕ →₀ ZMod 4)

private noncomputable def infS : Set infG :=
  Set.range (fun n : ℕ ↦ (Finsupp.single n (1 : ZMod 2), (0 : ℕ →₀ ZMod 4))) ∪
  Set.range (fun k : ℕ ↦ ((0 : ℕ →₀ ZMod 2), Finsupp.single k (1 : ZMod 4))) ∪
  Set.range (fun k : ℕ ↦ ((0 : ℕ →₀ ZMod 2), Finsupp.single k (-1 : ZMod 4)))

private lemma infS_neg : -infS = infS := by
  rw [neg_eq_self_iff_forall_neg_mem]
  rintro x ((⟨n, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩)
  · left; left; refine ⟨n, ?_⟩
    ext m
    · simp [Finsupp.single_apply]
    · simp
  · right; exact ⟨k, by ext m <;> simp [Finsupp.single_neg]⟩
  · left; right; exact ⟨k, by ext m <;> simp [Finsupp.single_neg]⟩

private lemma infS_zero_notMem : (0 : infG) ∉ infS := by
  rintro ((⟨n, hn⟩ | ⟨k, hk⟩) | ⟨k, hk⟩)
  · have h := congrArg (fun p : infG ↦ p.1 n) hn
    simp at h
  · have h := congrArg (fun p : infG ↦ p.2 k) hk
    simp only [Prod.snd_zero, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_same] at h
    revert h; decide
  · have h := congrArg (fun p : infG ↦ p.2 k) hk
    simp only [Prod.snd_zero, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_same] at h
    revert h; decide

private lemma infS_connected : (addCayley infS).Connected := by
  have ha_mem : ∀ a : ℕ →₀ ZMod 2, (a, (0 : ℕ →₀ ZMod 4)) ∈ AddSubgroup.closure infS := by
    intro a
    induction a using Finsupp.induction with
    | zero => exact (AddSubgroup.closure infS).zero_mem
    | single_add n c a' _ _ ih =>
      have heq : (Finsupp.single n c + a', (0 : ℕ →₀ ZMod 4)) =
          (Finsupp.single n c, 0) + (a', 0) := by ext <;> simp
      rw [heq]
      refine (AddSubgroup.closure infS).add_mem ?_ ih
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · rw [Finsupp.single_zero]; exact (AddSubgroup.closure infS).zero_mem
      · exact AddSubgroup.subset_closure (Or.inl (Or.inl ⟨n, rfl⟩))
  have hb_mem : ∀ b : ℕ →₀ ZMod 4, ((0 : ℕ →₀ ZMod 2), b) ∈ AddSubgroup.closure infS := by
    intro b
    induction b using Finsupp.induction with
    | zero => exact (AddSubgroup.closure infS).zero_mem
    | single_add k c b' _ _ ih =>
      have heq : ((0 : ℕ →₀ ZMod 2), Finsupp.single k c + b') =
          (0, Finsupp.single k c) + (0, b') := by ext <;> simp
      rw [heq]
      refine (AddSubgroup.closure infS).add_mem ?_ ih
      have hfk : ((0 : ℕ →₀ ZMod 2), Finsupp.single k (1 : ZMod 4)) ∈ AddSubgroup.closure infS :=
        AddSubgroup.subset_closure (Or.inl (Or.inr ⟨k, rfl⟩))
      rcases zmod4_eq_cases c with rfl | rfl | rfl | rfl
      · rw [Finsupp.single_zero]; exact (AddSubgroup.closure infS).zero_mem
      · exact hfk
      · have h2 : ((0 : ℕ →₀ ZMod 2), Finsupp.single k (2 : ZMod 4)) =
            (0, Finsupp.single k (1 : ZMod 4)) + (0, Finsupp.single k (1 : ZMod 4)) := by
          ext <;> simp [show (2 : ZMod 4) = 1 + 1 by decide]
        rw [h2]; exact (AddSubgroup.closure infS).add_mem hfk hfk
      · exact AddSubgroup.subset_closure (Or.inr ⟨k, by
          ext <;> simp [show (-1 : ZMod 4) = 3 by decide]⟩)
  rw [addCayley_connected_iff, eq_top_iff]
  rintro ⟨a, b⟩ _
  have hab : (a, b) = (a, (0 : ℕ →₀ ZMod 4)) + ((0 : ℕ →₀ ZMod 2), b) := by ext <;> simp
  rw [hab]
  exact (AddSubgroup.closure infS).add_mem (ha_mem a) (hb_mem b)

private lemma infS_isCCA : IsCCA infS := by
  rw [isCCA_iff_forall_index_abelianCayleyTSet_le_two infS_neg infS_connected]
  intro s hs hs4
  have hk_case : ∃ k : ℕ, 2 • s = ((0 : ℕ →₀ ZMod 2), Finsupp.single k (2 : ZMod 4)) := by
    rcases hs with (⟨n, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩
    · exfalso
      have h2 : 2 • (Finsupp.single n (1 : ZMod 2), (0 : ℕ →₀ ZMod 4)) = (0, 0) := by
        rw [two_nsmul]
        ext m
        · simp only [Prod.fst_add, Finsupp.add_apply, Finsupp.single_apply,
            Finsupp.coe_zero, Pi.zero_apply]
          split_ifs <;> decide
        · simp
      have hdvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2
      rw [hs4] at hdvd; revert hdvd; decide
    · refine ⟨k, ?_⟩
      rw [two_nsmul]
      ext m
      · simp
      · simp only [Prod.snd_add, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs <;> decide
    · refine ⟨k, ?_⟩
      rw [two_nsmul]
      ext m
      · simp
      · simp only [Prod.snd_add, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs <;> decide
  obtain ⟨k, h2s⟩ := hk_case
  rw [h2s]
  let c : infG := ((0 : ℕ →₀ ZMod 2), Finsupp.single k (2 : ZMod 4))
  let H := AddSubgroup.closure (abelianCayleyTSet infS c)
  have hen_mem : ∀ n : ℕ, (Finsupp.single n (1 : ZMod 2), (0 : ℕ →₀ ZMod 4)) ∈ H := fun n ↦
    AddSubgroup.subset_closure (mem_abelianCayleyTSet_iff.mpr (Or.inl ⟨Or.inl (Or.inl ⟨n, rfl⟩),
      fun heq ↦ by
        have h2k := congrArg (fun p : infG ↦ p.2 k) heq
        simp only [c, two_nsmul, Prod.snd_add, Finsupp.zero_apply, add_zero,
          Finsupp.single_eq_same] at h2k
        exact absurd h2k (by decide)⟩))
  have hfm_mem : ∀ m : ℕ, m ≠ k →
      ((0 : ℕ →₀ ZMod 2), Finsupp.single m (1 : ZMod 4)) ∈ H := fun m hm ↦
    AddSubgroup.subset_closure (mem_abelianCayleyTSet_iff.mpr (Or.inl ⟨Or.inl (Or.inr ⟨m, rfl⟩),
      fun heq ↦ by
        have h2m := congrArg (fun p : infG ↦ p.2 m) heq
        simp only [c, two_nsmul, Prod.snd_add, Finsupp.add_apply,
          Finsupp.single_eq_same, Finsupp.single_eq_of_ne hm] at h2m
        exact absurd h2m (by decide)⟩))
  have ha_mem : ∀ a : ℕ →₀ ZMod 2, (a, (0 : ℕ →₀ ZMod 4)) ∈ H := by
    intro a
    induction a using Finsupp.induction with
    | zero => exact H.zero_mem
    | single_add n d a' _ _ ih =>
      have heq : (Finsupp.single n d + a', (0 : ℕ →₀ ZMod 4)) =
          (Finsupp.single n d, 0) + (a', 0) := by ext <;> simp
      rw [heq]; refine H.add_mem ?_ ih
      rcases zmod2_eq_zero_or_one d with rfl | rfl
      · rw [Finsupp.single_zero]; exact H.zero_mem
      · exact hen_mem n
  have hb_erase_mem : ∀ b : ℕ →₀ ZMod 4, b k = 0 → ((0 : ℕ →₀ ZMod 2), b) ∈ H := by
    intro b hbk
    induction b using Finsupp.induction with
    | zero => exact H.zero_mem
    | single_add m d b' hm hd ih =>
      have hmk : m ≠ k := by
        rintro rfl
        have hsum : (Finsupp.single m d + b') m = 0 := hbk
        rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hm,
          add_zero] at hsum
        exact hd hsum
      have hb'k : b' k = 0 := by
        have hsum : (Finsupp.single m d + b') k = 0 := hbk
        rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hmk.symm, zero_add] at hsum
      have heq : ((0 : ℕ →₀ ZMod 2), Finsupp.single m d + b') =
          (0, Finsupp.single m d) + (0, b') := by ext <;> simp
      rw [heq]; refine H.add_mem ?_ (ih hb'k)
      have hdm : ((0 : ℕ →₀ ZMod 2), Finsupp.single m d) =
          d.val • ((0 : ℕ →₀ ZMod 2), Finsupp.single m (1 : ZMod 4)) := by ext <;> simp
      rw [hdm]; exact H.nsmul_mem (hfm_mem m hmk) d.val
  have hc_mem : c ∈ H := AddSubgroup.subset_closure (mem_abelianCayleyTSet_iff.mpr (Or.inr rfl))
  let fk : infG := ((0 : ℕ →₀ ZMod 2), Finsupp.single k (1 : ZMod 4))
  have hq_cases : ∀ q : infG ⧸ H, q = 0 ∨ q = (fk : infG ⧸ H) := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H g =>
      rcases g with ⟨a, b⟩
      have hb_split : b = b.erase k + Finsupp.single k (b k) :=
        (Finsupp.erase_add_single k b).symm
      have hmod :
          ((a, b) : infG ⧸ H) = (((0 : ℕ →₀ ZMod 2), Finsupp.single k (b k)) : infG ⧸ H) := by
        rw [QuotientAddGroup.eq]
        have hdiff : -(a, b) + ((0 : ℕ →₀ ZMod 2), Finsupp.single k (b k)) =
            -((a, (0 : ℕ →₀ ZMod 4)) + ((0 : ℕ →₀ ZMod 2), b.erase k)) := by
          ext m
          · simp
          · nth_rw 1 [hb_split]
            simp only [Prod.snd_add, Prod.snd_neg, Finsupp.coe_add, Finsupp.coe_neg,
              Pi.add_apply, Pi.neg_apply, Finsupp.zero_apply, neg_add_rev]
            abel
        rw [hdiff]
        exact H.neg_mem (H.add_mem (ha_mem a) (hb_erase_mem (b.erase k) Finsupp.erase_same))
      rw [hmod]
      rcases zmod4_eq_cases (b k) with h0 | h1 | h2 | h3
      · left; rw [h0, Finsupp.single_zero]; exact QuotientAddGroup.mk_zero H
      · right; rw [h1]
      · left; rw [h2]; exact (QuotientAddGroup.eq_zero_iff c).mpr hc_mem
      · right; rw [QuotientAddGroup.eq]
        have hdiff : -((0 : ℕ →₀ ZMod 2), Finsupp.single k (b k)) + fk = c := by
          ext m
          · simp [fk, c]
          · simp only [Prod.snd_add, Prod.snd_neg, Finsupp.coe_add, Finsupp.coe_neg,
              Pi.add_apply, Pi.neg_apply, fk, c, h3]
            by_cases hm : m = k
            · subst hm; simp only [Finsupp.single_eq_same]; decide
            · simp [hm]
        rw [hdiff]; exact hc_mem
  let f : Bool → infG ⧸ H := fun b ↦ if b then (fk : infG ⧸ H) else 0
  have hf : Function.Surjective f := fun q ↦ by
    rcases hq_cases q with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  let _ : Finite (infG ⧸ H) := Finite.of_surjective f hf
  rw [ENat.card_eq_coe_natCard]
  have hcard : Nat.card (infG ⧸ H) ≤ 2 := by simpa using Nat.card_le_card_of_surjective f hf
  exact_mod_cast hcard

private noncomputable def infPsiFun (g : infG) : infG :=
  (g.1.comapDomain (· + 2) (add_left_injective 2).injOn,
    Finsupp.single (0 : ℕ) (fourCycleEquiv (g.1 0, g.1 1)) +
      g.2.mapDomain (fun x : ℕ ↦ x + 1))

private noncomputable def infPsiInv (g : infG) : infG :=
  (Finsupp.single (0 : ℕ) (fourCycleEquiv.symm (g.2 0)).1 +
      Finsupp.single (1 : ℕ) (fourCycleEquiv.symm (g.2 0)).2 +
      g.1.mapDomain (fun x : ℕ ↦ x + 2),
    g.2.comapDomain (· + 1) (add_left_injective 1).injOn)

private noncomputable def infPsiEquiv : infG ≃ infG where
  toFun := infPsiFun
  invFun := infPsiInv
  left_inv g := by
    rcases g with ⟨a, b⟩
    ext n
    · dsimp only [infPsiFun, infPsiInv]
      have h0 : (Finsupp.single (0 : ℕ) (fourCycleEquiv (a 0, a 1)) +
          b.mapDomain (fun x : ℕ ↦ x + 1)) 0 = fourCycleEquiv (a 0, a 1) := by
        simp [Finsupp.mapDomain_of_notMem_range _ _ zero_notMem_range_add_one]
      rw [h0, Equiv.symm_apply_apply]
      rcases n with _ | _ | n
      · simp [Finsupp.mapDomain_of_notMem_range _ _ zero_notMem_range_add_two]
      · simp [Finsupp.mapDomain_of_notMem_range _ _ one_notMem_range_add_two]
      · simp [Finsupp.mapDomain_apply_of_injective (add_left_injective 2)]
    · simp only [infPsiFun, infPsiInv, Finsupp.comapDomain_apply, Finsupp.add_apply]
      rw [Finsupp.single_eq_of_ne (Nat.succ_ne_zero n), zero_add,
        Finsupp.mapDomain_apply_of_injective (add_left_injective 1)]
  right_inv g := by
    rcases g with ⟨a', b'⟩
    ext n
    · simp only [infPsiFun, infPsiInv, Finsupp.comapDomain_apply, Finsupp.add_apply]
      rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega),
        zero_add, zero_add, Finsupp.mapDomain_apply_of_injective (add_left_injective 2)]
    · dsimp only [infPsiFun, infPsiInv]
      have h01 :
          ((Finsupp.single (0 : ℕ) (fourCycleEquiv.symm (b' 0)).1 +
              Finsupp.single (1 : ℕ) (fourCycleEquiv.symm (b' 0)).2 +
              a'.mapDomain (fun x : ℕ ↦ x + 2)) 0,
            (Finsupp.single (0 : ℕ) (fourCycleEquiv.symm (b' 0)).1 +
              Finsupp.single (1 : ℕ) (fourCycleEquiv.symm (b' 0)).2 +
              a'.mapDomain (fun x : ℕ ↦ x + 2)) 1) =
          fourCycleEquiv.symm (b' 0) := by
        ext <;> simp [Finsupp.mapDomain_of_notMem_range _ _ zero_notMem_range_add_two,
          Finsupp.mapDomain_of_notMem_range _ _ one_notMem_range_add_two]
      rw [h01, Equiv.apply_symm_apply]
      rcases n with _ | n
      · simp [Finsupp.mapDomain_of_notMem_range _ _ zero_notMem_range_add_one]
      · simp [Finsupp.single_eq_of_ne (Nat.succ_ne_zero n),
          Finsupp.mapDomain_apply_of_injective (add_left_injective 1), Finsupp.comapDomain_apply]

private lemma infPsiFun_step_single01 (i : ℕ) (hi : i = 0 ∨ i = 1) (g : infG) :
    -infPsiFun g + infPsiFun (g + (Finsupp.single i (1 : ZMod 2), 0)) =
      (0, Finsupp.single 0 (1 : ZMod 4)) ∨
    -infPsiFun g + infPsiFun (g + (Finsupp.single i (1 : ZMod 2), 0)) =
      (0, Finsupp.single 0 (-1 : ZMod 4)) := by
  rcases g with ⟨a, b⟩
  have h1 : (a + Finsupp.single i (1 : ZMod 2)).comapDomain (· + 2)
      (add_left_injective 2).injOn =
      a.comapDomain (· + 2) (add_left_injective 2).injOn := by
    ext m
    simp only [Finsupp.comapDomain_apply, Finsupp.add_apply]
    rw [Finsupp.single_eq_of_ne (show m + 2 ≠ i by rcases hi with rfl | rfl <;> omega), add_zero]
  have hprod : (a, b) + (Finsupp.single i (1 : ZMod 2), (0 : ℕ →₀ ZMod 4)) =
      (a + Finsupp.single i (1 : ZMod 2), b) := Prod.ext rfl (add_zero b)
  have hdiff : -infPsiFun (a, b) + infPsiFun (a + Finsupp.single i (1 : ZMod 2), b) =
      (0, Finsupp.single 0
        (fourCycleEquiv ((a + Finsupp.single i (1 : ZMod 2)) 0,
          (a + Finsupp.single i (1 : ZMod 2)) 1) - fourCycleEquiv (a 0, a 1))) := by
    refine Prod.ext ?_ ?_
    · simp [infPsiFun, h1]
    · ext m
      rcases m with _ | m
      · simp only [Prod.snd_add, Prod.snd_neg, Finsupp.coe_add, Finsupp.coe_neg,
          Pi.add_apply, Pi.neg_apply, infPsiFun, Finsupp.single_eq_same,
          Finsupp.mapDomain_of_notMem_range _ _ zero_notMem_range_add_one, add_zero]
        exact neg_add_eq_sub _ _
      · simp [infPsiFun, Finsupp.single_eq_of_ne (Nat.succ_ne_zero m)]
  have hstep : fourCycleEquiv ((a + Finsupp.single i (1 : ZMod 2)) 0,
        (a + Finsupp.single i (1 : ZMod 2)) 1) - fourCycleEquiv (a 0, a 1) = 1 ∨
      fourCycleEquiv ((a + Finsupp.single i (1 : ZMod 2)) 0,
        (a + Finsupp.single i (1 : ZMod 2)) 1) - fourCycleEquiv (a 0, a 1) = -1 := by
    rcases hi with rfl | rfl
    · have ha01 : ((a + Finsupp.single (0 : ℕ) (1 : ZMod 2)) 0,
          (a + Finsupp.single (0 : ℕ) (1 : ZMod 2)) 1) = (a 0 + 1, a 1) := by ext <;> simp
      rw [ha01]; generalize a 0 = u; generalize a 1 = v; fin_cases u <;> fin_cases v <;> decide
    · have ha01 : ((a + Finsupp.single (1 : ℕ) (1 : ZMod 2)) 0,
          (a + Finsupp.single (1 : ℕ) (1 : ZMod 2)) 1) = (a 0, a 1 + 1) := by ext <;> simp
      rw [ha01]; generalize a 0 = u; generalize a 1 = v; fin_cases u <;> fin_cases v <;> decide
  rw [hprod, hdiff]
  rcases hstep with hc | hc <;> rw [hc]
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma infPsiFun_step_mem_and_pm :
    (∀ g : infG, ∀ s ∈ infS, -infPsiFun g + infPsiFun (g + s) ∈ infS) ∧
    (∀ g h : infG, ∀ s ∈ infS,
      -infPsiFun h + infPsiFun (h + s) = -infPsiFun g + infPsiFun (g + s) ∨
      -infPsiFun h + infPsiFun (h + s) = -(-infPsiFun g + infPsiFun (g + s))) := by
  have hstep_en : ∀ (g : infG) (n : ℕ),
      -infPsiFun g + infPsiFun (g + (Finsupp.single (n + 2) (1 : ZMod 2), 0)) =
        (Finsupp.single n (1 : ZMod 2), 0) := by
    rintro ⟨a, b⟩ n
    refine Prod.ext ?_ ?_
    · ext m
      simp only [Prod.fst_add, Prod.fst_neg, Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply,
        Pi.neg_apply, infPsiFun, Finsupp.comapDomain_apply, Finsupp.single_apply,
        Nat.add_right_cancel_iff]
      rw [neg_add_cancel_left]
    · simp [infPsiFun]
  have hstep_fk : ∀ (g : infG) (k : ℕ) (c : ZMod 4),
      -infPsiFun g + infPsiFun (g + (0, Finsupp.single k c)) =
        (0, Finsupp.single (k + 1) c) := by
    rintro ⟨a, b⟩ k c
    refine Prod.ext ?_ ?_
    · simp [infPsiFun]
    · simp only [Prod.snd_add, Prod.snd_neg, infPsiFun, Prod.fst_add, add_zero,
        Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      abel
  constructor
  · intro g s hs
    rcases hs with (⟨n, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩
    · rcases n with _ | _ | n
      · rcases infPsiFun_step_single01 0 (Or.inl rfl) g with h | h <;> rw [h]
        · exact Or.inl (Or.inr ⟨0, rfl⟩)
        · exact Or.inr ⟨0, rfl⟩
      · rcases infPsiFun_step_single01 (0 + 1) (Or.inr rfl) g with h | h <;> rw [h]
        · exact Or.inl (Or.inr ⟨0, rfl⟩)
        · exact Or.inr ⟨0, rfl⟩
      · rw [hstep_en g n]; exact Or.inl (Or.inl ⟨n, rfl⟩)
    · rw [hstep_fk g k 1]; exact Or.inl (Or.inr ⟨k + 1, rfl⟩)
    · rw [hstep_fk g k (-1)]; exact Or.inr ⟨k + 1, rfl⟩
  · intro g h s hs
    rcases hs with (⟨n, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩
    · rcases n with _ | _ | n
      · rcases infPsiFun_step_single01 0 (Or.inl rfl) g with hg | hg <;>
          rcases infPsiFun_step_single01 0 (Or.inl rfl) h with hh | hh
        · exact Or.inl (hh.trans hg.symm)
        · exact Or.inr (by rw [hh, hg]; ext m <;> simp [Finsupp.single_neg])
        · exact Or.inr (by rw [hh, hg]; ext m <;> simp [Finsupp.single_neg])
        · exact Or.inl (hh.trans hg.symm)
      · rcases infPsiFun_step_single01 (0 + 1) (Or.inr rfl) g with hg | hg <;>
          rcases infPsiFun_step_single01 (0 + 1) (Or.inr rfl) h with hh | hh
        · exact Or.inl (hh.trans hg.symm)
        · exact Or.inr (by rw [hh, hg]; ext m <;> simp [Finsupp.single_neg])
        · exact Or.inr (by rw [hh, hg]; ext m <;> simp [Finsupp.single_neg])
        · exact Or.inl (hh.trans hg.symm)
      · rw [hstep_en g n, hstep_en h n]; exact Or.inl rfl
    · rw [hstep_fk g k 1, hstep_fk h k 1]; exact Or.inl rfl
    · rw [hstep_fk g k (-1), hstep_fk h k (-1)]; exact Or.inl rfl

private lemma infPsiInv_step_mem_single0 (a' : ℕ →₀ ZMod 2) (b' : ℕ →₀ ZMod 4) (c : ZMod 4)
    (hc_pm : c = 1 ∨ c = -1) :
    -infPsiInv (a', b') + infPsiInv ((a', b') + (0, Finsupp.single 0 c)) ∈ infS := by
  have hsymm_pm : ∀ (x : ZMod 4),
      fourCycleEquiv.symm (x + c) - fourCycleEquiv.symm x = (1, 0) ∨
      fourCycleEquiv.symm (x + c) - fourCycleEquiv.symm x = (0, 1) := by
    intro x; rcases hc_pm with rfl | rfl <;> fin_cases x <;> decide
  have hdiff : -infPsiInv (a', b') + infPsiInv ((a', b') + (0, Finsupp.single 0 c)) =
      (Finsupp.single 0 ((fourCycleEquiv.symm (b' 0 + c)).1 - (fourCycleEquiv.symm (b' 0)).1) +
        Finsupp.single 1 ((fourCycleEquiv.symm (b' 0 + c)).2 - (fourCycleEquiv.symm (b' 0)).2),
        0) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_neg, Prod.snd_add, add_zero, infPsiInv,
        Finsupp.add_apply, Finsupp.single_eq_same]
      rw [Finsupp.single_sub, Finsupp.single_sub]
      abel
    · ext m
      simp only [Prod.snd_add, Prod.snd_neg, Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply,
        Pi.neg_apply, infPsiInv, Finsupp.comapDomain_apply, Finsupp.coe_zero, Pi.zero_apply]
      rw [Finsupp.single_eq_of_ne (Nat.succ_ne_zero m), add_zero, neg_add_cancel]
  rw [hdiff]
  rcases hsymm_pm (b' 0) with h10 | h01
  · have h1 := congrArg Prod.fst h10
    have h2 := congrArg Prod.snd h10
    simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
    rw [h1, h2, Finsupp.single_zero, add_zero]
    exact Or.inl (Or.inl ⟨0, rfl⟩)
  · have h1 := congrArg Prod.fst h01
    have h2 := congrArg Prod.snd h01
    simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
    rw [h1, h2, Finsupp.single_zero, zero_add]
    exact Or.inl (Or.inl ⟨1, rfl⟩)

private lemma infPsiInv_step_mem :
    ∀ g : infG, ∀ t ∈ infS, -infPsiInv g + infPsiInv (g + t) ∈ infS := by
  rintro ⟨a', b'⟩ t ((⟨n, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩)
  · have h : -infPsiInv (a', b') + infPsiInv ((a', b') + (Finsupp.single n (1 : ZMod 2), 0)) =
        (Finsupp.single (n + 2) (1 : ZMod 2), 0) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.fst_neg, Prod.snd_add, add_zero, infPsiInv,
          Finsupp.mapDomain_add, Finsupp.mapDomain_single]
        abel
      · simp [infPsiInv]
    rw [h]; exact Or.inl (Or.inl ⟨n + 2, rfl⟩)
  · rcases k with _ | k
    · exact infPsiInv_step_mem_single0 a' b' 1 (Or.inl rfl)
    · have h : -infPsiInv (a', b') + infPsiInv ((a', b') + (0, Finsupp.single (k + 1) 1)) =
          (0, Finsupp.single k (1 : ZMod 4)) := by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Prod.fst_neg, Prod.snd_add, add_zero, infPsiInv,
            Finsupp.add_apply]
          rw [Finsupp.single_eq_of_ne (Nat.succ_ne_zero k).symm, add_zero]
          abel
        · ext m
          simp only [Prod.snd_add, Prod.snd_neg, Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply,
            Pi.neg_apply, infPsiInv, Finsupp.comapDomain_apply, Finsupp.single_apply,
            Nat.add_right_cancel_iff]
          rw [neg_add_cancel_left]
      rw [h]; exact Or.inl (Or.inr ⟨k, rfl⟩)
  · rcases k with _ | k
    · exact infPsiInv_step_mem_single0 a' b' (-1) (Or.inr rfl)
    · have h : -infPsiInv (a', b') + infPsiInv ((a', b') + (0, Finsupp.single (k + 1) (-1))) =
          (0, Finsupp.single k (-1 : ZMod 4)) := by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Prod.fst_neg, Prod.snd_add, add_zero, infPsiInv,
            Finsupp.add_apply]
          rw [Finsupp.single_eq_of_ne (Nat.succ_ne_zero k).symm, add_zero]
          abel
        · ext m
          simp only [Prod.snd_add, Prod.snd_neg, Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply,
            Pi.neg_apply, infPsiInv, Finsupp.comapDomain_apply, Finsupp.single_apply,
            Nat.add_right_cancel_iff]
          rw [neg_add_cancel_left]
      rw [h]; exact Or.inr ⟨k, rfl⟩

/-- Infinite single-graph counterexample showing that `SimpleGraph.IsWeakChromaticIso` is strictly
weaker than `SimpleGraph.IsChromaticIso` for infinite generating sets, even for automorphisms of
a strongly CCA connected symmetric abelian Cayley graph on a non-finitely-generated group. -/
theorem weakChromIso_infinite_counterexample :
    let G := (ℕ →₀ ZMod 2) × (ℕ →₀ ZMod 4);
    let S : Set G :=
      Set.range (fun n : ℕ ↦ (Finsupp.single n (1 : ZMod 2), (0 : ℕ →₀ ZMod 4))) ∪
      Set.range (fun k : ℕ ↦ ((0 : ℕ →₀ ZMod 2), Finsupp.single k (1 : ZMod 4))) ∪
      Set.range (fun k : ℕ ↦ ((0 : ℕ →₀ ZMod 2), Finsupp.single k (-1 : ZMod 4)));
    -S = S ∧ (0 : G) ∉ S ∧ (addCayley S).Connected ∧ IsCCA S ∧ IsStronglyCCA S ∧
      ∃ ψ : addCayley S ≃g addCayley S,
        IsWeakChromaticIso S S ψ ∧ ¬ IsChromaticIso S S ψ ∧
        ¬ IsAffineBijection (ψ : G → G) := by
  change -infS = infS ∧ (0 : infG) ∉ infS ∧ (addCayley infS).Connected ∧ IsCCA infS ∧
    IsStronglyCCA infS ∧ ∃ ψ : addCayley infS ≃g addCayley infS,
      IsWeakChromaticIso infS infS ψ ∧ ¬ IsChromaticIso infS infS ψ ∧
      ¬ IsAffineBijection (ψ : infG → infG)
  have hS : -infS = infS := infS_neg
  have h0 : (0 : infG) ∉ infS := infS_zero_notMem
  have hc : (addCayley infS).Connected := infS_connected
  have hCCA : IsCCA infS := infS_isCCA
  have hStrong : IsStronglyCCA infS := (isCCA_iff_isStronglyCCA hS hc).mp hCCA
  obtain ⟨hfwd, hpm⟩ := infPsiFun_step_mem_and_pm
  let ψ : addCayley infS ≃g addCayley infS :=
    { toEquiv := infPsiEquiv
      map_rel_iff' := fun {u v} ↦ by
        rw [addCayley_adj_of_neg_eq hS, addCayley_adj_of_neg_eq hS]
        constructor
        · rintro ⟨hxy, ht⟩
          refine ⟨fun heq ↦ hxy (congrArg infPsiEquiv heq), ?_⟩
          have hu : infPsiInv (infPsiFun u) = u := infPsiEquiv.left_inv u
          have hv : infPsiInv (infPsiFun v) = v := infPsiEquiv.left_inv v
          have h_eq : -u + v = -infPsiInv (infPsiFun u) +
              infPsiInv (infPsiFun u + (-infPsiFun u + infPsiFun v)) := by
            rw [hu, add_neg_cancel_left, hv]
          rw [h_eq]
          exact infPsiInv_step_mem (infPsiFun u) (-infPsiFun u + infPsiFun v) ht
        · rintro ⟨huv, hs⟩
          refine ⟨fun heq ↦ huv (infPsiEquiv.injective heq), ?_⟩
          have hv : v = u + (-u + v) := (add_neg_cancel_left u v).symm
          rw [hv]; exact hfwd u (-u + v) hs }
  have hweak : IsWeakChromaticIso infS infS ψ := by
    rw [isWeakChromaticIso_iff_cayleyStepFun hS hS Iff.rfl ψ]
    exact hpm
  let e0 : infG := (Finsupp.single 0 (1 : ZMod 2), (0 : ℕ →₀ ZMod 4))
  let f0 : infG := ((0 : ℕ →₀ ZMod 2), Finsupp.single 0 (1 : ZMod 4))
  have he0_mem : e0 ∈ infS := Or.inl (Or.inl ⟨0, rfl⟩)
  have hpsi0 : ψ 0 = 0 := by
    ext m
    · simp [ψ, infPsiEquiv, infPsiFun]
    · have hc0 : fourCycleEquiv (0, 0) = 0 := rfl
      simp [ψ, infPsiEquiv, infPsiFun, hc0]
  have hpsie0 : ψ e0 = f0 := by
    ext m
    · simp [ψ, infPsiEquiv, infPsiFun, e0, f0]
    · have hc1 : fourCycleEquiv (1, 0) = 1 := rfl
      simp [ψ, infPsiEquiv, infPsiFun, e0, f0, hc1]
  have hstep0 : cayleyStepFun ψ 0 e0 = f0 := by
    rw [cayleyStepFun_def, zero_add, hpsi0, hpsie0, neg_zero, zero_add]
  have he0_2 : e0 + e0 = 0 := by
    ext m
    · simp only [e0, Prod.fst_add, Finsupp.coe_add, Pi.add_apply, Prod.fst_zero,
        Finsupp.coe_zero, Pi.zero_apply]
      rw [Finsupp.single_apply]
      split_ifs
      · decide
      · simp
    · simp [e0]
  have hstepe0 : cayleyStepFun ψ e0 e0 = -f0 := by
    rw [cayleyStepFun_def, he0_2, hpsi0, hpsie0, add_zero]
  have hf0_ne : f0 ≠ -f0 := by
    intro heq
    have h := congrArg (fun p : infG ↦ p.2 0) heq
    simp only [f0, Prod.snd_neg, Finsupp.coe_neg, Pi.neg_apply, Finsupp.single_eq_same] at h
    exact absurd h (by decide)
  have hord_f0 : addOrderOf f0 = 4 := by
    refine addOrderOf_eq_four_of_nsmul ?_ ?_
    · ext m
      · simp [f0]
      · simp only [f0, Prod.smul_snd, nsmul_eq_mul, Finsupp.coe_smul, Pi.smul_apply,
          Prod.snd_zero, Finsupp.coe_zero, Pi.zero_apply]
        rw [Finsupp.single_apply]
        split_ifs
        · decide
        · simp
    · intro h
      have h0 := congrArg (fun p : infG ↦ p.2 0) h
      simp only [f0, two_nsmul, Prod.snd_add, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_eq_same, Prod.snd_zero, Finsupp.coe_zero, Pi.zero_apply] at h0
      revert h0; decide
  have hord_e0 : addOrderOf e0 = 2 := by
    refine addOrderOf_eq_two_of_nsmul (by simpa [two_nsmul] using he0_2) fun h ↦ ?_
    have h0 := congrArg (fun p : infG ↦ p.1 0) h
    simp [e0] at h0
  have hnot_chrom : ¬ IsChromaticIso infS infS ψ := by
    intro hchrom
    have heq := hchrom.addOrderOf_cayleyStepFun hS hS 0 he0_mem
    rw [hstep0, hord_f0, hord_e0] at heq
    exact absurd heq (by decide)
  have hnot_aff : ¬ IsAffineBijection (ψ : infG → infG) := by
    intro haff
    have hconst := (isAffineBijection_iff_cayleyStepFun_const hc ψ).mp haff 0 e0 e0 he0_mem
    rw [hstep0, hstepe0] at hconst
    exact hf0_ne hconst
  exact ⟨hS, h0, hc, hCCA, hStrong, ψ, hweak, hnot_chrom, hnot_aff⟩

/-- Counterexample showing that for an order-`4` element `s ∈ S` with
`2 < ENat.card (G ⧸ AddSubgroup.closure (abelianCayleyTSet S (2 • s)))`, it is still possible to
have `s ∈ AddSubgroup.closure (abelianCayleyTSet S (2 • s))`: in
`ZMod 8 × ZMod 2 × ZMod 2` with `s = (2, 0, 0)`, `(1, 0, 0) ∈ abelianCayleyTSet S (2 • s)` forces
`s ∈ ⟨T(S, 2 • s)⟩` while the quotient still has cardinality `4`. -/
theorem abelianStructure_erratum_counterexample :
    let G := ZMod 8 × ZMod 2 × ZMod 2;
    let S : Set G :=
      {(1, 0, 0), (-1, 0, 0), (2, 0, 0), (-2, 0, 0),
       (2, 1, 0), (-2, 1, 0), (2, 0, 1), (-2, 0, 1)};
    let s : G := (2, 0, 0);
    -S = S ∧ (0 : G) ∉ S ∧ (addCayley S).Connected ∧ s ∈ S ∧ addOrderOf s = 4 ∧
      2 < ENat.card (G ⧸ AddSubgroup.closure (abelianCayleyTSet S (2 • s))) ∧
      s ∈ AddSubgroup.closure (abelianCayleyTSet S (2 • s)) := by
  intro G S s
  have hS : -S = S := by
    rw [neg_eq_self_iff_forall_neg_mem]
    rintro ⟨a, b, c⟩ (h | h | h | h | h | h | h | h) <;> rw [h] <;> decide
  have h0 : (0 : G) ∉ S := by decide
  have hc : (addCayley S).Connected := by
    rw [addCayley_connected_iff, eq_top_iff]
    rintro ⟨a, b, c⟩ _
    have h100 : ((1 : ZMod 8), (0 : ZMod 2), (0 : ZMod 2)) ∈ AddSubgroup.closure S :=
      AddSubgroup.subset_closure (Or.inl rfl)
    have hn200 : ((-2 : ZMod 8), (0 : ZMod 2), (0 : ZMod 2)) ∈ AddSubgroup.closure S :=
      AddSubgroup.subset_closure (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have h210 : ((2 : ZMod 8), (1 : ZMod 2), (0 : ZMod 2)) ∈ AddSubgroup.closure S :=
      AddSubgroup.subset_closure (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    have h201 : ((2 : ZMod 8), (0 : ZMod 2), (1 : ZMod 2)) ∈ AddSubgroup.closure S :=
      AddSubgroup.subset_closure (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    have h010 : ((0 : ZMod 8), (1 : ZMod 2), (0 : ZMod 2)) ∈ AddSubgroup.closure S := by
      have heq : ((0 : ZMod 8), (1 : ZMod 2), (0 : ZMod 2)) =
          ((-2 : ZMod 8), 0, 0) + (2, 1, 0) := by decide
      rw [heq]; exact (AddSubgroup.closure S).add_mem hn200 h210
    have h001 : ((0 : ZMod 8), (0 : ZMod 2), (1 : ZMod 2)) ∈ AddSubgroup.closure S := by
      have heq : ((0 : ZMod 8), (0 : ZMod 2), (1 : ZMod 2)) =
          ((-2 : ZMod 8), 0, 0) + (2, 0, 1) := by decide
      rw [heq]; exact (AddSubgroup.closure S).add_mem hn200 h201
    have hsum : (a, b, c) =
        a.val • ((1 : ZMod 8), (0 : ZMod 2), (0 : ZMod 2)) +
        b.val • ((0 : ZMod 8), (1 : ZMod 2), (0 : ZMod 2)) +
        c.val • ((0 : ZMod 8), (0 : ZMod 2), (1 : ZMod 2)) := by ext <;> simp
    rw [hsum]
    exact (AddSubgroup.closure S).add_mem
      ((AddSubgroup.closure S).add_mem
        ((AddSubgroup.closure S).nsmul_mem h100 a.val)
        ((AddSubgroup.closure S).nsmul_mem h010 b.val))
      ((AddSubgroup.closure S).nsmul_mem h001 c.val)
  have hs : s ∈ S := Or.inr (Or.inr (Or.inl rfl))
  have hs4 : addOrderOf s = 4 := addOrderOf_eq_four_of_nsmul (by decide) (by decide)
  let H := AddSubgroup.closure (abelianCayleyTSet S (2 • s))
  have hs_mem : s ∈ H := by
    have h100_mem : ((1 : ZMod 8), (0 : ZMod 2), (0 : ZMod 2)) ∈ H :=
      AddSubgroup.subset_closure (mem_abelianCayleyTSet_iff.mpr (Or.inl ⟨Or.inl rfl, by decide⟩))
    have h2 : s = 2 • ((1 : ZMod 8), (0 : ZMod 2), (0 : ZMod 2)) := by decide
    rw [h2]; exact H.nsmul_mem h100_mem 2
  let π : G →+ ZMod 2 × ZMod 2 := AddMonoidHom.snd (ZMod 8) (ZMod 2 × ZMod 2)
  have hH_le : H ≤ π.ker := by
    rw [AddSubgroup.closure_le]
    intro x hx
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
    rw [mem_abelianCayleyTSet_iff] at hx
    rcases hx with ⟨hxS, hne⟩ | rfl
    · rcases hxS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · exact absurd (by decide : 2 • ((2 : ZMod 8), (0 : ZMod 2), (0 : ZMod 2)) = 2 • s) hne
      · exact absurd (by decide : 2 • ((-2 : ZMod 8), (0 : ZMod 2), (0 : ZMod 2)) = 2 • s) hne
      · exact absurd (by decide : 2 • ((2 : ZMod 8), (1 : ZMod 2), (0 : ZMod 2)) = 2 • s) hne
      · exact absurd (by decide : 2 • ((-2 : ZMod 8), (1 : ZMod 2), (0 : ZMod 2)) = 2 • s) hne
      · exact absurd (by decide : 2 • ((2 : ZMod 8), (0 : ZMod 2), (1 : ZMod 2)) = 2 • s) hne
      · exact absurd (by decide : 2 • ((-2 : ZMod 8), (0 : ZMod 2), (1 : ZMod 2)) = 2 • s) hne
    · exact show (2 • s).2 = 0 by decide
  let lift : G ⧸ H →+ ZMod 2 × ZMod 2 := QuotientAddGroup.lift H π fun x hx ↦ hH_le hx
  obtain ⟨r, hr⟩ := Function.surjective_iff_hasRightInverse.mp
    (fun p ↦ ⟨(((0 : ZMod 8), p) : G ⧸ H), rfl⟩ : Function.Surjective lift)
  have hle : (4 : ℕ∞) ≤ ENat.card (G ⧸ H) := by
    have hcard := ENat.card_le_card_of_injective hr.injective
    have h4 : ENat.card (ZMod 2 × ZMod 2) = 4 := by
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_prod, ZMod.card]; rfl
    rwa [h4] at hcard
  exact ⟨hS, h0, hc, hs, hs4, lt_of_lt_of_le (by decide : (2 : ℕ∞) < 4) hle, hs_mem⟩

/-- Counterexample showing that the generating set $S = H \cup \{s, t\}$ fails the symmetry
condition $-S = S$ in both structural cases of the converse construction (`ZMod 2 × ZMod 4 × ZMod 2`
with $s = (0, 1, 0), t = (0, 1, 1)$ and `ZMod 4 × ZMod 2 × ZMod 2` with $a = (1, 0, 0)$,
$s = (1, 1, 0), t = (1, 0, 1)$). -/
theorem abelianStructure_converse_symm_counterexample :
    let G₁ := ZMod 2 × ZMod 4 × ZMod 2;
    let H₁ : Set G₁ := {x | x.2 = (0, 0)};
    let S₁ : Set G₁ := H₁ ∪ {(0, 1, 0), (0, 1, 1)};
    let G₂ := ZMod 4 × ZMod 2 × ZMod 2;
    let H₂ : Set G₂ := {x | x.2 = (0, 0)};
    let S₂ : Set G₂ := H₂ ∪ {(1, 1, 0), (1, 0, 1)};
    AddSubgroup.closure S₁ = ⊤ ∧ -S₁ ≠ S₁ ∧
      addOrderOf ((1, 0, 0) : G₂) = 4 ∧ AddSubgroup.closure S₂ = ⊤ ∧ -S₂ ≠ S₂ := by
  intro G₁ H₁ S₁ G₂ H₂ S₂
  have hc₁ : AddSubgroup.closure S₁ = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨a, b, c⟩ _
    have ha : (a, (0 : ZMod 4), (0 : ZMod 2)) ∈ AddSubgroup.closure S₁ :=
      AddSubgroup.subset_closure (Or.inl rfl)
    have hs₁ : ((0 : ZMod 2), (1 : ZMod 4), (0 : ZMod 2)) ∈ AddSubgroup.closure S₁ :=
      AddSubgroup.subset_closure (Or.inr (Or.inl rfl))
    have ht₁ : ((0 : ZMod 2), (1 : ZMod 4), (1 : ZMod 2)) ∈ AddSubgroup.closure S₁ :=
      AddSubgroup.subset_closure (Or.inr (Or.inr rfl))
    have h001 : ((0 : ZMod 2), (0 : ZMod 4), (1 : ZMod 2)) ∈ AddSubgroup.closure S₁ := by
      have heq : ((0 : ZMod 2), (0 : ZMod 4), (1 : ZMod 2)) =
          ((0 : ZMod 2), (1 : ZMod 4), (1 : ZMod 2)) - (0, 1, 0) := by decide
      rw [heq]; exact (AddSubgroup.closure S₁).sub_mem ht₁ hs₁
    have hsum : (a, b, c) = (a, (0 : ZMod 4), (0 : ZMod 2)) +
        b.val • ((0 : ZMod 2), (1 : ZMod 4), (0 : ZMod 2)) +
        c.val • ((0 : ZMod 2), (0 : ZMod 4), (1 : ZMod 2)) := by ext <;> simp
    rw [hsum]
    exact (AddSubgroup.closure S₁).add_mem
      ((AddSubgroup.closure S₁).add_mem ha ((AddSubgroup.closure S₁).nsmul_mem hs₁ b.val))
      ((AddSubgroup.closure S₁).nsmul_mem h001 c.val)
  have hnsym₁ : -S₁ ≠ S₁ := by
    intro h
    have hmem : -((0 : ZMod 2), (1 : ZMod 4), (0 : ZMod 2)) ∈ -S₁ :=
      Set.neg_mem_neg.mpr (Or.inr (Or.inl rfl))
    rw [h] at hmem
    rcases hmem with hH | hH | hH <;> exact absurd hH (by decide)
  have ha4 : addOrderOf ((1, 0, 0) : G₂) = 4 :=
    addOrderOf_eq_four_of_nsmul (by decide) (by decide)
  have hc₂ : AddSubgroup.closure S₂ = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨a, b, c⟩ _
    have ha : (a, (0 : ZMod 2), (0 : ZMod 2)) ∈ AddSubgroup.closure S₂ :=
      AddSubgroup.subset_closure (Or.inl rfl)
    have h100 : ((1 : ZMod 4), (0 : ZMod 2), (0 : ZMod 2)) ∈ AddSubgroup.closure S₂ :=
      AddSubgroup.subset_closure (Or.inl rfl)
    have hs₂ : ((1 : ZMod 4), (1 : ZMod 2), (0 : ZMod 2)) ∈ AddSubgroup.closure S₂ :=
      AddSubgroup.subset_closure (Or.inr (Or.inl rfl))
    have ht₂ : ((1 : ZMod 4), (0 : ZMod 2), (1 : ZMod 2)) ∈ AddSubgroup.closure S₂ :=
      AddSubgroup.subset_closure (Or.inr (Or.inr rfl))
    have h010 : ((0 : ZMod 4), (1 : ZMod 2), (0 : ZMod 2)) ∈ AddSubgroup.closure S₂ := by
      have heq : ((0 : ZMod 4), (1 : ZMod 2), (0 : ZMod 2)) =
          ((1 : ZMod 4), (1 : ZMod 2), (0 : ZMod 2)) - (1, 0, 0) := by decide
      rw [heq]; exact (AddSubgroup.closure S₂).sub_mem hs₂ h100
    have h001 : ((0 : ZMod 4), (0 : ZMod 2), (1 : ZMod 2)) ∈ AddSubgroup.closure S₂ := by
      have heq : ((0 : ZMod 4), (0 : ZMod 2), (1 : ZMod 2)) =
          ((1 : ZMod 4), (0 : ZMod 2), (1 : ZMod 2)) - (1, 0, 0) := by decide
      rw [heq]; exact (AddSubgroup.closure S₂).sub_mem ht₂ h100
    have hsum : (a, b, c) = (a, (0 : ZMod 2), (0 : ZMod 2)) +
        b.val • ((0 : ZMod 4), (1 : ZMod 2), (0 : ZMod 2)) +
        c.val • ((0 : ZMod 4), (0 : ZMod 2), (1 : ZMod 2)) := by ext <;> simp
    rw [hsum]
    exact (AddSubgroup.closure S₂).add_mem
      ((AddSubgroup.closure S₂).add_mem ha ((AddSubgroup.closure S₂).nsmul_mem h010 b.val))
      ((AddSubgroup.closure S₂).nsmul_mem h001 c.val)
  have hnsym₂ : -S₂ ≠ S₂ := by
    intro h
    have hmem : -((1 : ZMod 4), (1 : ZMod 2), (0 : ZMod 2)) ∈ -S₂ :=
      Set.neg_mem_neg.mpr (Or.inr (Or.inl rfl))
    rw [h] at hmem
    rcases hmem with hH | hH | hH <;> exact absurd hH (by decide)
  exact ⟨hc₁, hnsym₁, ha4, hc₂, hnsym₂⟩

end ErrataCounterexamples

section NonVacuityBenchmarks

private def zmod4SwapFun (x : ZMod 4 × ZMod 2) : ZMod 4 × ZMod 2 :=
  if x = (0, 0) then (2, 0) else if x = (2, 0) then (0, 0) else x

private lemma zmod4SwapFun_invol (x : ZMod 4 × ZMod 2) :
    zmod4SwapFun (zmod4SwapFun x) = x := by
  rcases x with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

private lemma zmod4SwapFun_step (g : ZMod 4 × ZMod 2) {s : ZMod 4 × ZMod 2}
    (hs : s ∈ ({(1, 0), (-1, 0), (1, 1), (-1, 1)} : Set (ZMod 4 × ZMod 2))) :
    zmod4SwapFun (g + s) = zmod4SwapFun g + s ∨ zmod4SwapFun (g + s) = zmod4SwapFun g - s := by
  rcases g with ⟨a, b⟩
  rcases hs with rfl | rfl | rfl | rfl <;> fin_cases a <;> fin_cases b <;> decide

/-- Concrete finite non-CCA and non-strongly-CCA witness on `ZMod 4 × ZMod 2` with
`S = {(1, 0), (-1, 0), (1, 1), (-1, 1)}`, including an explicit non-affine colour-preserving
(and chromatic) automorphism. -/
theorem zmod4_prod_zmod2_not_isCCA_witness :
    let S : Set (ZMod 4 × ZMod 2) := {(1, 0), (-1, 0), (1, 1), (-1, 1)};
    -S = S ∧ (0 : ZMod 4 × ZMod 2) ∉ S ∧ (addCayley S).Connected ∧
      ¬ IsCCA S ∧ ¬ IsStronglyCCA S ∧
      ∃ φ : addCayley S ≃g addCayley S,
        IsColourPreservingAut S φ ∧ IsChromaticIso S S φ ∧
        ¬ IsAffineBijection (φ : ZMod 4 × ZMod 2 → ZMod 4 × ZMod 2) := by
  let S : Set (ZMod 4 × ZMod 2) := {(1, 0), (-1, 0), (1, 1), (-1, 1)}
  have hS : -S = S := by
    rw [neg_eq_self_iff_forall_neg_mem]
    rintro ⟨a, b⟩ (h | h | h | h) <;> rw [h] <;> decide
  have h0 : (0 : ZMod 4 × ZMod 2) ∉ S := by decide
  have hgen : AddSubgroup.closure ({(1, 0), (1, 1)} : Set (ZMod 4 × ZMod 2)) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨a, b⟩ _
    have h10 : ((1 : ZMod 4), (0 : ZMod 2)) ∈
        AddSubgroup.closure ({(1, 0), (1, 1)} : Set (ZMod 4 × ZMod 2)) :=
      AddSubgroup.subset_closure (Or.inl rfl)
    have h11 : ((1 : ZMod 4), (1 : ZMod 2)) ∈
        AddSubgroup.closure ({(1, 0), (1, 1)} : Set (ZMod 4 × ZMod 2)) :=
      AddSubgroup.subset_closure (Or.inr rfl)
    fin_cases a <;> fin_cases b
    · exact (AddSubgroup.closure _).zero_mem
    · exact (AddSubgroup.closure _).sub_mem h11 h10
    · exact h10
    · exact h11
    · exact (AddSubgroup.closure _).add_mem h10 h10
    · exact (AddSubgroup.closure _).add_mem h10 h11
    · exact (AddSubgroup.closure _).neg_mem h10
    · exact (AddSubgroup.closure _).sub_mem h11 ((AddSubgroup.closure _).add_mem h10 h10)
  have hc : (addCayley S).Connected := by
    rw [addCayley_connected_iff, eq_top_iff, ← hgen, AddSubgroup.closure_le]
    rintro x (rfl | rfl)
    · exact AddSubgroup.subset_closure (Or.inl rfl)
    · exact AddSubgroup.subset_closure (Or.inr (Or.inr (Or.inl rfl)))
  have ha4 : addOrderOf ((1, 0) : ZMod 4 × ZMod 2) = 4 :=
    addOrderOf_eq_four_of_nsmul (by decide) (by decide)
  have hb4 : addOrderOf ((1, 1) : ZMod 4 × ZMod 2) = 4 :=
    addOrderOf_eq_four_of_nsmul (by decide) (by decide)
  have hnot_CCA : ¬ IsCCA S :=
    (not_isCCA_two_gen_iff hgen).mpr ⟨⟨AddEquiv.refl _⟩, ha4, hb4⟩
  have hnot_strong : ¬ IsStronglyCCA S :=
    fun hstr ↦ hnot_CCA ((isCCA_iff_isStronglyCCA hS hc).mpr hstr)
  have h_fwd : ∀ a b : ZMod 4 × ZMod 2,
      (addCayley S).Adj a b → (addCayley S).Adj (zmod4SwapFun a) (zmod4SwapFun b) := by
    intro a b hadj
    obtain ⟨hne, hs⟩ := (addCayley_adj_of_neg_eq hS).mp hadj
    rw [addCayley_adj_of_neg_eq hS]
    refine ⟨fun heq ↦ hne ?_, ?_⟩
    · have := congrArg zmod4SwapFun heq
      rwa [zmod4SwapFun_invol, zmod4SwapFun_invol] at this
    · set t := -a + b
      have hab : a + t = b := add_neg_cancel_left a b
      rw [← hab, neg_add_eq_sub]
      rcases zmod4SwapFun_step a hs with h1 | h1
      · rw [h1, add_sub_cancel_left]; exact hs
      · rw [h1, sub_sub_cancel_left]; exact (neg_eq_self_iff_forall_neg_mem.mp hS) t hs
  let φ : addCayley S ≃g addCayley S :=
    { toFun := zmod4SwapFun
      invFun := zmod4SwapFun
      left_inv := zmod4SwapFun_invol
      right_inv := zmod4SwapFun_invol
      map_rel_iff' := fun {a b} ↦
        ⟨fun h ↦ by simpa [zmod4SwapFun_invol] using h_fwd (zmod4SwapFun a) (zmod4SwapFun b) h,
          h_fwd a b⟩ }
  have hφ_col : IsColourPreservingAut S φ := by
    rw [isColourPreservingAut_iff]
    intro g s hs
    exact zmod4SwapFun_step g hs
  have hφ_chrom : IsChromaticIso S S φ := hφ_col.isChromaticIso
  have hφ_not_aff : ¬ IsAffineBijection (φ : ZMod 4 × ZMod 2 → ZMod 4 × ZMod 2) := by
    intro haff
    have hconst := (isAffineBijection_iff_cayleyStepFun_const hc φ).mp haff (0, 1) (0, 0) (1, 0)
      (Or.inl rfl)
    rw [cayleyStepFun_def, cayleyStepFun_def] at hconst
    change -zmod4SwapFun (0, 1) + zmod4SwapFun ((0, 1) + (1, 0)) =
      -zmod4SwapFun (0, 0) + zmod4SwapFun ((0, 0) + (1, 0)) at hconst
    revert hconst
    decide
  exact ⟨hS, h0, hc, hnot_CCA, hnot_strong, φ, hφ_col, hφ_chrom, hφ_not_aff⟩

/-- Positive-regime benchmark on `ZMod 3 × ZMod 2` with `S = {(1, 0), (-1, 0), (0, 1)}`:
connected symmetric Cayley graph that is CCA and strongly CCA, so every chromatic automorphism
is an affine bijection. -/
theorem zmod3_prod_zmod2_isCCA_witness :
    let S : Set (ZMod 3 × ZMod 2) := {(1, 0), (-1, 0), (0, 1)};
    -S = S ∧ (0 : ZMod 3 × ZMod 2) ∉ S ∧ (addCayley S).Connected ∧
      IsCCA S ∧ IsStronglyCCA S ∧
      ∀ φ : addCayley S ≃g addCayley S,
        IsChromaticIso S S φ →
        IsAffineBijection (φ : ZMod 3 × ZMod 2 → ZMod 3 × ZMod 2) := by
  let S : Set (ZMod 3 × ZMod 2) := {(1, 0), (-1, 0), (0, 1)}
  have hS : -S = S := by
    rw [neg_eq_self_iff_forall_neg_mem]
    rintro ⟨a, b⟩ (h | h | h) <;> rw [h] <;> decide
  have h0 : (0 : ZMod 3 × ZMod 2) ∉ S := by decide
  have hc : (addCayley S).Connected := by
    rw [addCayley_connected_iff, eq_top_iff]
    rintro ⟨a, b⟩ _
    have h10 : ((1 : ZMod 3), (0 : ZMod 2)) ∈ AddSubgroup.closure S :=
      AddSubgroup.subset_closure (Or.inl rfl)
    have h01 : ((0 : ZMod 3), (1 : ZMod 2)) ∈ AddSubgroup.closure S :=
      AddSubgroup.subset_closure (Or.inr (Or.inr rfl))
    fin_cases a <;> fin_cases b
    · exact (AddSubgroup.closure S).zero_mem
    · exact h01
    · exact h10
    · exact (AddSubgroup.closure S).add_mem h10 h01
    · exact (AddSubgroup.closure S).add_mem h10 h10
    · exact (AddSubgroup.closure S).add_mem ((AddSubgroup.closure S).add_mem h10 h10) h01
  have hno4 : ∀ s : ZMod 3 × ZMod 2, addOrderOf s ≠ 4 := by
    intro s hs4
    have h6 : ∀ x : ZMod 3 × ZMod 2, 6 • x = 0 := by decide
    have hdvd : addOrderOf s ∣ 6 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (h6 s)
    rw [hs4] at hdvd; revert hdvd; decide
  have hCCA : IsCCA S :=
    (isCCA_iff_forall_index_abelianCayleyTSet_le_two hS hc).mpr fun s _ hs4 ↦
      absurd hs4 (hno4 s)
  have hStrong : IsStronglyCCA S := (isCCA_iff_isStronglyCCA hS hc).mp hCCA
  have hall : ∀ φ : addCayley S ≃g addCayley S, IsChromaticIso S S φ →
      IsAffineBijection (φ : ZMod 3 × ZMod 2 → ZMod 3 × ZMod 2) :=
    ((tfae_forall_isChromaticIso_isAffineBijection hS hS hc hc
      ⟨Iso.refl, (isColourPreservingAut_refl S).isChromaticIso⟩).out 1 2).mpr
      fun s _ hs4 ↦ absurd hs4 (hno4 s)
  exact ⟨hS, h0, hc, hCCA, hStrong, hall⟩

/-- The finitely generated infinite abelian group `ℤ × ZMod 4 × ZMod 2` admits a connected
symmetric non-CCA Cayley graph. -/
theorem int_prod_zmod4_prod_zmod2_not_isCCA :
    ∃ S : Set (ℤ × ZMod 4 × ZMod 2), -S = S ∧ (addCayley S).Connected ∧ ¬ IsCCA S := by
  rw [exists_not_isCCA_iff_of_fg]
  obtain ⟨H, he⟩ := exists_inl_split_addEquiv ℤ (ZMod 4 × ZMod 2)
  exact ⟨H, Or.inl he⟩

/-- Every connected symmetric Cayley graph on the finitely generated infinite abelian group
`ℤ × ZMod 2` is CCA. -/
theorem int_prod_zmod2_all_isCCA (S : Set (ℤ × ZMod 2)) (hS : -S = S)
    (hc : (addCayley S).Connected) : IsCCA S := by
  rw [isCCA_iff_forall_index_abelianCayleyTSet_le_two hS hc]
  rintro ⟨k, a⟩ _ hord
  exfalso
  have h4 : 4 • (k, a) = (0, 0) := by
    rw [← hord]; exact addOrderOf_nsmul_eq_zero (k, a)
  have hk0 : k = 0 := by
    have hk4 : (4 : ℤ) * k = 0 := by
      have h := congrArg Prod.fst h4
      simpa [nsmul_eq_mul] using h
    omega
  have h2 : 2 • (k, a) = (0, 0) := by
    subst hk0; ext
    · simp
    · change 2 • a = 0; fin_cases a <;> decide
  have hdvd : addOrderOf (k, a) ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2
  rw [hord] at hdvd; revert hdvd; decide

/-- The non-finitely-generated abelian group `(ℕ →₀ ZMod 2) × ZMod 4 × ZMod 2` admits a
connected symmetric non-CCA Cayley graph. -/
theorem finsupp_zmod2_prod_zmod4_prod_zmod2_not_isCCA :
    ¬ AddGroup.FG ((ℕ →₀ ZMod 2) × ZMod 4 × ZMod 2) ∧
      ∃ S : Set ((ℕ →₀ ZMod 2) × ZMod 4 × ZMod 2),
        -S = S ∧ (addCayley S).Connected ∧ ¬ IsCCA S := by
  constructor
  · intro hfg
    have hfg1 : AddGroup.FG (ℕ →₀ ZMod 2) :=
      AddGroup.fg_of_surjective
        (f := AddMonoidHom.fst (ℕ →₀ ZMod 2) (ZMod 4 × ZMod 2)) (fun x ↦ ⟨(x, 0, 0), rfl⟩)
    obtain ⟨T, hT⟩ := AddGroup.exists_of_isAddFG (ℕ →₀ ZMod 2)
    let N : ℕ := (T.biUnion Finsupp.support).sup id + 1
    have hmem_zero : ∀ x ∈ AddSubgroup.closure (T : Set (ℕ →₀ ZMod 2)), x N = 0 := by
      intro x hx
      induction hx using AddSubgroup.closure_induction with
      | mem y hy =>
        by_contra hne
        have hsup : N ∈ T.biUnion Finsupp.support :=
          Finset.mem_biUnion.mpr ⟨y, hy, Finsupp.mem_support_iff.mpr hne⟩
        have hle : N ≤ (T.biUnion Finsupp.support).sup id := Finset.le_sup (f := id) hsup
        omega
      | zero => simp
      | add y z _ _ ihy ihz => simp [ihy, ihz]
      | neg y _ ihy => simp [ihy]
    have hsingle : Finsupp.single N (1 : ZMod 2) ∈
        AddSubgroup.closure (T : Set (ℕ →₀ ZMod 2)) :=
      hT ▸ AddSubgroup.mem_top _
    have h10 := hmem_zero _ hsingle
    rw [Finsupp.single_eq_same] at h10
    revert h10; decide
  · rw [exists_not_isCCA_iff_directSum_four]
    obtain ⟨H, he⟩ := exists_inl_split_addEquiv (ℕ →₀ ZMod 2) (ZMod 4 × ZMod 2)
    exact ⟨H, Or.inl he⟩

end NonVacuityBenchmarks

end Papers.arxiv_2609_09563
