module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Bedratyuk, "The Action of the Lie
   Algebra $\mathfrak{sl}_n$ on Colored Graphs and Multicolored Johnson Graphs",
   arXiv:2607.13208, https://arxiv.org/abs/2607.13208. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13208.TensorAction
public import TauCeti.LinearAlgebra.SymmetricPower.Basic
public import TauCeti.LinearAlgebra.SymmetricPower.Basis
public import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.Rational
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic

import TauCeti.RepresentationTheory.ClassicalGroups.ExtremeShape
import TauCeti.RepresentationTheory.Symmetric.TensorAction.Invariants

/-!
# Three-State Colored Graphs and the Action of `sl_3`

Formalizes Section 7 of Leonid Bedratyuk, *"The Action of the Lie Algebra
$\mathfrak{sl}_n$ on Colored Graphs and Multicolored Johnson Graphs"*, `arXiv:2607.13208`:
explicit `sl_3` Cartan/root actions on `coloredGraphBasis N 3`, symmetrized elements `a_{i,j}`
and `𝒮_m^{(3)} = (permRep 3 m).invariants` (`\label{thm:sl3_symmetrized}`, all `i, j : ℤ`), and
the `sl_3`-module isomorphism `𝒮_m^{(3)} ≅ Sym^m(ℂ^3)` (`§7.2`) with divided-power basis.

## Main declarations

- `Papers.arxiv_2607_13208.sl3H1`, `sl3H2`, `sl3H1_coloredGraphBasis`, `sl3H2_coloredGraphBasis`,
  `coloredGraphDiagLieRep_{10,01,20,02,12,21}_coloredGraphBasis`
- `Papers.arxiv_2607_13208.symElem`, `coloredGraphSymElem`, `symmetrizedSubspace`,
  `symmetrizedSubspace_eq_invariants`, `tensorUnitOp_{01,10,02,20,12,21}_symElem`,
  `diagSlRep_sl3H1_symElem`, `diagSlRep_sl3H2_symElem`
- `Papers.arxiv_2607_13208.symOfCounts`, `toTensorPower_symmetricPower_basis`,
  `symmetrizedEquivSymPower`, `symmetrizedEquivSymPower_symElem`

## Source correspondence & errata

- `stattya_sl_n_colored_graphs_eng.tex`: Section 7 (`\label{sl3}`, lines 1500–1689).
- Source discrepancies: None.
-/

public section

open scoped TensorProduct Finset Nat
open Matrix PiTensorProduct Function

namespace Papers.arxiv_2607_13208

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Three-State `sl_3` Generators on Colored Graphs -/

section Generators

/-- First Cartan generator `H_1 = E_{00} - E_{11}` of `sl_3(ℂ)`. -/
noncomputable def sl3H1 : LieAlgebra.SpecialLinear.sl (Fin 3) ℂ := slCartan 3 0

theorem sl3H1_def : sl3H1 = slCartan 3 0 := (rfl)

@[simp] theorem sl3H1_coe :
    (sl3H1 : Matrix (Fin 3) (Fin 3) ℂ) = matrixUnit 3 0 0 - matrixUnit 3 1 1 := by
  rw [sl3H1_def, slCartan_coe]; rfl

/-- Second Cartan generator `H_2 = E_{11} - E_{22}` of `sl_3(ℂ)`. -/
noncomputable def sl3H2 : LieAlgebra.SpecialLinear.sl (Fin 3) ℂ := slCartan 3 1

theorem sl3H2_def : sl3H2 = slCartan 3 1 := (rfl)

@[simp] theorem sl3H2_coe :
    (sl3H2 : Matrix (Fin 3) (Fin 3) ℂ) = matrixUnit 3 1 1 - matrixUnit 3 2 2 := by
  rw [sl3H2_def, slCartan_coe]; rfl

/-- Action of `H_1` on a three-state basis graph: `H_1 x_{S_0,S_1,S_2} = (|S_0| - |S_1|) x`. -/
theorem sl3H1_coloredGraphBasis (N : ℕ) (c : ColoredGraph N 3) :
    coloredGraphDiagLieRep N 3 (sl3H1 : Matrix (Fin 3) (Fin 3) ℂ) (coloredGraphBasis N 3 c) =
      (((colorClass c 0).card : ℂ) - ((colorClass c 1).card : ℂ)) •
        coloredGraphBasis N 3 c := by
  rw [sl3H1_coe, map_sub, LinearMap.sub_apply, coloredGraphDiagLieRep_single_self,
    coloredGraphDiagLieRep_single_self, ← sub_smul]

/-- Action of `H_2` on a three-state basis graph: `H_2 x_{S_0,S_1,S_2} = (|S_1| - |S_2|) x`. -/
theorem sl3H2_coloredGraphBasis (N : ℕ) (c : ColoredGraph N 3) :
    coloredGraphDiagLieRep N 3 (sl3H2 : Matrix (Fin 3) (Fin 3) ℂ) (coloredGraphBasis N 3 c) =
      (((colorClass c 1).card : ℂ) - ((colorClass c 2).card : ℂ)) •
        coloredGraphBasis N 3 c := by
  rw [sl3H2_coe, map_sub, LinearMap.sub_apply, coloredGraphDiagLieRep_single_self,
    coloredGraphDiagLieRep_single_self, ← sub_smul]

/-- Moving an edge `e ∈ S_b` to color `a ≠ b` updates `(S_a, S_b, S_k)` cleanly. -/
theorem colorClass_update_of_mem {N : ℕ} {c : ColoredGraph N 3} {e : CompleteEdgePos N}
    {a b : Fin 3} (hab : a ≠ b) (he : e ∈ colorClass c b) :
    colorClass (Function.update c e a) a = insert e (colorClass c a) ∧
      colorClass (Function.update c e a) b = (colorClass c b).erase e ∧
      ∀ k : Fin 3, k ≠ a → k ≠ b → colorClass (Function.update c e a) k = colorClass c k := by
  have hce : c e = b := (mem_colorClass c b e).mp he
  refine ⟨?_, ?_, fun k hka hkb => ?_⟩
  · ext f; simp only [mem_colorClass, Finset.mem_insert]; by_cases hfe : f = e <;> simp [hfe]
  · ext f; simp only [mem_colorClass, Finset.mem_erase]; by_cases hfe : f = e <;> simp [hfe, hab]
  · ext f; simp only [mem_colorClass]
    by_cases hfe : f = e <;> simp [hfe, hce, hka.symm, hkb.symm]

/-- Root operator `ℰ_{10} : 0 ↦ 1` on `𝒞_N^{(3)}`. -/
theorem coloredGraphDiagLieRep_10_coloredGraphBasis (N : ℕ) (c : ColoredGraph N 3) :
    coloredGraphDiagLieRep N 3 (matrixUnit 3 1 0) (coloredGraphBasis N 3 c) =
      ∑ e ∈ colorClass c 0, coloredGraphBasis N 3 (Function.update c e 1) :=
  coloredGraphDiagLieRep_single N 3 1 0 c

/-- Root operator `ℰ_{01} : 1 ↦ 0` on `𝒞_N^{(3)}`. -/
theorem coloredGraphDiagLieRep_01_coloredGraphBasis (N : ℕ) (c : ColoredGraph N 3) :
    coloredGraphDiagLieRep N 3 (matrixUnit 3 0 1) (coloredGraphBasis N 3 c) =
      ∑ e ∈ colorClass c 1, coloredGraphBasis N 3 (Function.update c e 0) :=
  coloredGraphDiagLieRep_single N 3 0 1 c

/-- Root operator `ℰ_{20} : 0 ↦ 2` on `𝒞_N^{(3)}`. -/
theorem coloredGraphDiagLieRep_20_coloredGraphBasis (N : ℕ) (c : ColoredGraph N 3) :
    coloredGraphDiagLieRep N 3 (matrixUnit 3 2 0) (coloredGraphBasis N 3 c) =
      ∑ e ∈ colorClass c 0, coloredGraphBasis N 3 (Function.update c e 2) :=
  coloredGraphDiagLieRep_single N 3 2 0 c

/-- Root operator `ℰ_{02} : 2 ↦ 0` on `𝒞_N^{(3)}`. -/
theorem coloredGraphDiagLieRep_02_coloredGraphBasis (N : ℕ) (c : ColoredGraph N 3) :
    coloredGraphDiagLieRep N 3 (matrixUnit 3 0 2) (coloredGraphBasis N 3 c) =
      ∑ e ∈ colorClass c 2, coloredGraphBasis N 3 (Function.update c e 0) :=
  coloredGraphDiagLieRep_single N 3 0 2 c

/-- Root operator `ℰ_{12} : 2 ↦ 1` on `𝒞_N^{(3)}`. -/
theorem coloredGraphDiagLieRep_12_coloredGraphBasis (N : ℕ) (c : ColoredGraph N 3) :
    coloredGraphDiagLieRep N 3 (matrixUnit 3 1 2) (coloredGraphBasis N 3 c) =
      ∑ e ∈ colorClass c 2, coloredGraphBasis N 3 (Function.update c e 1) :=
  coloredGraphDiagLieRep_single N 3 1 2 c

/-- Root operator `ℰ_{21} : 1 ↦ 2` on `𝒞_N^{(3)}`. -/
theorem coloredGraphDiagLieRep_21_coloredGraphBasis (N : ℕ) (c : ColoredGraph N 3) :
    coloredGraphDiagLieRep N 3 (matrixUnit 3 2 1) (coloredGraphBasis N 3 c) =
      ∑ e ∈ colorClass c 1, coloredGraphBasis N 3 (Function.update c e 2) :=
  coloredGraphDiagLieRep_single N 3 2 1 c

end Generators

/-! ### 2. Symmetrized Elements `a_{i,j}`, `𝒮_m^{(3)}`, and `thm:sl3_symmetrized` -/

section Symmetrized

/-- Symmetrized element `a_{i,j}` in `(ℂ^3)^{⊗m}` summing words with `i` ones and `j` twos,
extended by `0` outside `0 ≤ i`, `0 ≤ j`, `i + j ≤ m`. -/
noncomputable def symElem (m : ℕ) (i j : ℤ) : ⨂[ℂ]^m (Fin 3 → ℂ) :=
  if 0 ≤ i ∧ 0 ≤ j ∧ i + j ≤ (m : ℤ) then
    ∑ w ∈ Finset.univ.filter (fun w : Fin m → Fin 3 =>
        wordProfile w 1 = i.toNat ∧ wordProfile w 2 = j.toNat),
      TauCeti.tensorPowerBasis ℂ 3 m w
  else 0

theorem symElem_def (m : ℕ) (i j : ℤ) : symElem m i j =
    if 0 ≤ i ∧ 0 ≤ j ∧ i + j ≤ (m : ℤ) then
      ∑ w ∈ Finset.univ.filter (fun w : Fin m → Fin 3 =>
          wordProfile w 1 = i.toNat ∧ wordProfile w 2 = j.toNat),
        TauCeti.tensorPowerBasis ℂ 3 m w else 0 := (rfl)

theorem symElem_eq_zero_of_not {m : ℕ} {i j : ℤ} (h : ¬ (0 ≤ i ∧ 0 ≤ j ∧ i + j ≤ (m : ℤ))) :
    symElem m i j = 0 := by rw [symElem_def, ite_eq_right_iff.mpr fun h' => absurd h' h]

theorem symElem_of_nat {m i j : ℕ} (hij : i + j ≤ m) : symElem m i j =
    ∑ w ∈ Finset.univ.filter (fun w : Fin m → Fin 3 => wordProfile w 1 = i ∧ wordProfile w 2 = j),
      TauCeti.tensorPowerBasis ℂ 3 m w := by
  have h : 0 ≤ (i : ℤ) ∧ 0 ≤ (j : ℤ) ∧ (i : ℤ) + j ≤ (m : ℤ) :=
    ⟨Int.natCast_nonneg i, Int.natCast_nonneg j, by exact_mod_cast hij⟩
  rw [symElem_def, ite_eq_left_iff.mpr fun h' => absurd h h']; simp only [Int.toNat_natCast]

/-- Integer-predicate form of `symElem`, valid for all `i, j : ℤ`. -/
theorem symElem_eq_sum_int (m : ℕ) (i j : ℤ) : symElem m i j =
    ∑ w ∈ Finset.univ.filter (fun w : Fin m → Fin 3 =>
        (wordProfile w 1 : ℤ) = i ∧ (wordProfile w 2 : ℤ) = j),
      TauCeti.tensorPowerBasis ℂ 3 m w := by
  by_cases h : 0 ≤ i ∧ 0 ≤ j ∧ i + j ≤ (m : ℤ)
  · rw [symElem_def, ite_eq_left_iff.mpr fun h' => absurd h h']
    congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · rw [symElem_eq_zero_of_not h, eq_comm, Finset.sum_eq_zero]; intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hs : wordProfile w 0 + wordProfile w 1 + wordProfile w 2 = m := by
      rw [← Fin.sum_univ_three, sum_wordProfile]
    exact False.elim (h ⟨by omega, by omega, by omega⟩)

/-- Symmetrized colored-graph element `a_{i,j}` in `𝒞_N^{(3)}`. -/
noncomputable def coloredGraphSymElem (N : ℕ) (i j : ℤ) : ColoredGraphSpace N 3 :=
  if 0 ≤ i ∧ 0 ≤ j ∧ i + j ≤ (N.choose 2 : ℤ) then
    ∑ c ∈ Finset.univ.filter (fun c : ColoredGraph N 3 =>
        (colorClass c 1).card = i.toNat ∧ (colorClass c 2).card = j.toNat),
      coloredGraphBasis N 3 c
  else 0

theorem coloredGraphSymElem_def (N : ℕ) (i j : ℤ) : coloredGraphSymElem N i j =
    if 0 ≤ i ∧ 0 ≤ j ∧ i + j ≤ (N.choose 2 : ℤ) then
      ∑ c ∈ Finset.univ.filter (fun c : ColoredGraph N 3 =>
          (colorClass c 1).card = i.toNat ∧ (colorClass c 2).card = j.toNat),
        coloredGraphBasis N 3 c else 0 := (rfl)

private lemma wordProfile_comp_symm_enum {N : ℕ} (enum : CompleteEdgePos N ≃ Fin (N.choose 2))
    (c : ColoredGraph N 3) (a : Fin 3) : wordProfile (c ∘ enum.symm) a = (colorClass c a).card := by
  rw [wordProfile_def]
  exact Finset.card_bij (fun s _ => enum.symm s)
    (fun s hs => (mem_colorClass c a (enum.symm s)).mpr (Finset.mem_filter.mp hs).2)
    (fun _ _ _ _ h => enum.symm.injective h) fun e he => ⟨enum e, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (mem_colorClass c a e).mp he⟩, enum.symm_apply_apply e⟩

/-- Under `coloredGraphEquivTensorPower`, `coloredGraphSymElem N i j` maps to
`symElem (N.choose 2) i j`. -/
theorem coloredGraphEquivTensorPower_coloredGraphSymElem (N : ℕ)
    (enum : CompleteEdgePos N ≃ Fin (N.choose 2)) (i j : ℤ) :
    coloredGraphEquivTensorPower N 3 enum (coloredGraphSymElem N i j) =
      symElem (N.choose 2) i j := by
  rw [coloredGraphSymElem_def, symElem_def]; split_ifs with h
  · rw [map_sum]
    refine Finset.sum_bij (fun c _ => c ∘ enum.symm)
      (fun c hc => by simpa [wordProfile_comp_symm_enum] using hc)
      (fun _ _ _ _ hcomp => funext fun e => by simpa using congrFun hcomp (enum e))
      (fun w hw => ⟨w ∘ enum, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hw' := (Finset.mem_filter.mp hw).2
        have h1 := wordProfile_comp_symm_enum enum (w ∘ enum) 1
        have h2 := wordProfile_comp_symm_enum enum (w ∘ enum) 2
        have hc : (w ∘ enum) ∘ enum.symm = w := funext fun _ => by simp
        rw [hc] at h1 h2; exact ⟨h1.symm.trans hw'.1, h2.symm.trans hw'.2⟩⟩,
        funext fun _ => by simp⟩) fun c _ => coloredGraphEquivTensorPower_basis N 3 enum c
  · simp

/-- The symmetrized subspace `𝒮_m^{(3)} = span {a_{i,j} : i, j ≥ 0, i + j ≤ m}`. -/
noncomputable def symmetrizedSubspace (m : ℕ) : Submodule ℂ (⨂[ℂ]^m (Fin 3 → ℂ)) :=
  Submodule.span ℂ {v | ∃ (i j : ℕ), i + j ≤ m ∧ v = symElem m i j}

theorem symmetrizedSubspace_def (m : ℕ) : symmetrizedSubspace m =
    Submodule.span ℂ {v | ∃ (i j : ℕ), i + j ≤ m ∧ v = symElem m i j} := (rfl)

theorem symElem_mem_symmetrizedSubspace {m i j : ℕ} (hij : i + j ≤ m) :
    symElem m i j ∈ symmetrizedSubspace m := Submodule.subset_span ⟨i, j, hij, rfl⟩

theorem symElem_int_mem_symmetrizedSubspace (m : ℕ) (i j : ℤ) :
    symElem m i j ∈ symmetrizedSubspace m := by
  by_cases h : 0 ≤ i ∧ 0 ≤ j ∧ i + j ≤ (m : ℤ)
  · rw [← Int.toNat_of_nonneg h.1, ← Int.toNat_of_nonneg h.2.1]
    exact symElem_mem_symmetrizedSubspace (by omega)
  · rw [symElem_eq_zero_of_not h]; exact Submodule.zero_mem _

private lemma wordProfile_comp_perm {m n : ℕ} (w : Fin m → Fin n) (σ : Equiv.Perm (Fin m))
    (a : Fin n) : wordProfile (w ∘ σ) a = wordProfile w a := by
  rw [wordProfile_def, wordProfile_def]
  exact Finset.card_bij (fun s _ => σ s)
    (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
    (fun _ _ _ _ h => σ.injective h) fun s hs => ⟨σ.symm s, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hs).2⟩, σ.apply_symm_apply s⟩

/-- Every symmetrized generator `a_{i,j}` is `S_m`-invariant. -/
theorem symElem_mem_invariants (m : ℕ) (i j : ℤ) :
    symElem m i j ∈ (permRep 3 m).invariants := by
  rw [Representation.mem_invariants]; intro σ; rw [symElem_eq_sum_int, map_sum]
  refine Finset.sum_bij (fun w _ => w ∘ σ.symm)
    (fun w hw => by simpa [wordProfile_comp_perm] using hw)
    (fun _ _ _ _ h => funext fun s => by simpa using congrFun h (σ s))
    (fun w hw => ⟨w ∘ σ, by simpa [wordProfile_comp_perm] using hw, funext fun _ => by simp⟩)
    fun w _ => TauCeti.permTensorAction_tensorPowerBasis ℂ 3 m σ w

private lemma wordProfile_eq_of_one_two {m : ℕ} {u v : Fin m → Fin 3}
    (h1 : wordProfile u 1 = wordProfile v 1) (h2 : wordProfile u 2 = wordProfile v 2) :
    wordProfile u = wordProfile v := by
  have hsum (x : Fin m → Fin 3) : wordProfile x 0 + wordProfile x 1 + wordProfile x 2 = m := by
    rw [← Fin.sum_univ_three, sum_wordProfile]
  have hsu := hsum u; have hsv := hsum v
  ext a; fin_cases a <;> first | exact h1 | exact h2 | (dsimp; omega)

private lemma exists_perm_of_wordProfile_eq {m : ℕ} {u v : Fin m → Fin 3}
    (h1 : wordProfile u 1 = wordProfile v 1) (h2 : wordProfile u 2 = wordProfile v 2) :
    ∃ σ : Equiv.Perm (Fin m), u ∘ σ = v := by
  rw [← Sym.ofFn_eq_ofFn_iff]; apply Sym.ext; apply Multiset.ext.mpr; intro a
  rw [Sym.count_coe_ofFn, Sym.count_coe_ofFn, ← wordProfile_def, ← wordProfile_def,
    wordProfile_eq_of_one_two h1 h2]

private lemma sym_ofFn_eq_iff_wordProfile {m : ℕ} {u v : Fin m → Fin 3} :
    Sym.ofFn u = Sym.ofFn v ↔
      wordProfile u 1 = wordProfile v 1 ∧ wordProfile u 2 = wordProfile v 2 :=
  ⟨fun h => let ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp h
      ⟨hσ ▸ (wordProfile_comp_perm u σ 1).symm, hσ ▸ (wordProfile_comp_perm u σ 2).symm⟩,
    fun ⟨h1, h2⟩ => Sym.ofFn_eq_ofFn_iff.mpr (exists_perm_of_wordProfile_eq h1 h2)⟩

/-- `𝒮_m^{(3)}` is precisely the `S_m`-invariant subspace of `(ℂ^3)^{⊗m}`. -/
theorem symmetrizedSubspace_eq_invariants (m : ℕ) :
    symmetrizedSubspace m = (permRep 3 m).invariants := by
  refine le_antisymm ?_ ?_
  · rw [symmetrizedSubspace_def, Submodule.span_le]
    rintro _ ⟨i, j, _, rfl⟩; exact symElem_mem_invariants m i j
  · intro x hx; set b := TauCeti.tensorPowerBasis ℂ 3 m
    have hconst : ∀ {u v : Fin m → Fin 3}, wordProfile u 1 = wordProfile v 1 →
        wordProfile u 2 = wordProfile v 2 → b.repr x u = b.repr x v := by
      intro u v h1 h2; obtain ⟨σ, rfl⟩ := exists_perm_of_wordProfile_eq h1 h2
      have hinv : permRep 3 m σ⁻¹ x = x := (Representation.mem_invariants _ _).mp hx σ⁻¹
      have hcomp : b.repr (permRep 3 m σ⁻¹ x) (u ∘ σ) = b.repr x u := by
        conv_lhs => rw [← b.sum_repr x]
        simp_rw [map_sum, map_smul, show ∀ w, permRep 3 m σ⁻¹ (b w) = b (fun i => w (σ i)) from
          fun w => TauCeti.permTensorAction_tensorPowerBasis ℂ 3 m σ⁻¹ w]
        simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, b.repr_self, Finsupp.single_apply,
          smul_eq_mul]
        rw [Finset.sum_eq_single u (fun w _ hwu => by
          have hne : (fun i => w (σ i)) ≠ u ∘ σ := fun heq => hwu <| funext fun s => by
            simpa using congrFun heq (σ.symm s)
          simp [hne]) (fun hm => absurd (Finset.mem_univ _) hm)]
        simp [Function.comp_def]
      rw [hinv] at hcomp; exact hcomp.symm
    rw [← b.sum_repr x, ← Finset.sum_fiberwise Finset.univ (Sym.ofFn : (Fin m → Fin 3) → _)]
    refine Submodule.sum_mem _ fun s _ => ?_
    obtain ⟨w₀, rfl⟩ := Sym.ofFn_surjective s
    have hle : wordProfile w₀ 1 + wordProfile w₀ 2 ≤ m := by
      have hs : wordProfile w₀ 0 + wordProfile w₀ 1 + wordProfile w₀ 2 = m := by
        rw [← Fin.sum_univ_three, sum_wordProfile]
      omega
    have hfib : (∑ w ∈ Finset.univ.filter (fun w : Fin m → Fin 3 => Sym.ofFn w = Sym.ofFn w₀),
          b.repr x w • b w) = b.repr x w₀ • symElem m (wordProfile w₀ 1) (wordProfile w₀ 2) := by
      rw [symElem_of_nat hle, Finset.smul_sum]
      refine Finset.sum_congr (by ext w; simp [sym_ofFn_eq_iff_wordProfile]) fun w hw => ?_
      have hw' := (Finset.mem_filter.mp hw).2
      rw [hconst hw'.1.symm hw'.2.symm]
    rw [hfib]; exact Submodule.smul_mem _ _ (symElem_mem_symmetrizedSubspace hle)

private lemma wordProfile_update_int {m : ℕ} {w : Fin m → Fin 3} {s : Fin m}
    {a b : Fin 3} (hab : a ≠ b) (hws : w s = b) (c : Fin 3) :
    (wordProfile (Function.update w s a) c : ℤ) =
      (wordProfile w c : ℤ) + (if c = a then 1 else 0) - (if c = b then 1 else 0) := by
  simp only [wordProfile_def]
  by_cases hca : c = a
  · subst hca; have hs : s ∉ Finset.univ.filter (w · = c) := by simp [hws, hab.symm]
    rw [show Finset.univ.filter (Function.update w s c · = c) =
        insert s (Finset.univ.filter (w · = c)) from by
      ext t; by_cases hts : t = s <;> simp [hts, hws, hab.symm], Finset.card_insert_of_notMem hs]
    simp [hab]
  · by_cases hcb : c = b
    · subst hcb; have hs : s ∈ Finset.univ.filter (w · = c) := by simp [hws]
      rw [show Finset.univ.filter (Function.update w s a · = c) =
          (Finset.univ.filter (w · = c)).erase s from by
        ext t; by_cases hts : t = s <;> simp [hts, hab], Finset.card_erase_of_mem hs]
      have hpos := Finset.card_pos.mpr ⟨s, hs⟩; simp only [hca, ↓reduceIte, add_zero]; omega
    · rw [show Finset.univ.filter (Function.update w s a · = c) =
          Finset.univ.filter (w · = c) from by
        ext t; by_cases hts : t = s <;> simp [hts, hws, Ne.symm hca, Ne.symm hcb]]
      simp [hca, hcb]

private noncomputable def delta1 (a : Fin 3) : ℤ := if a = 1 then 1 else 0
private noncomputable def delta2 (a : Fin 3) : ℤ := if a = 2 then 1 else 0

private lemma tensorUnitOp_symElem_ne (m : ℕ) {a b : Fin 3} (hab : a ≠ b) (i j : ℤ) :
    tensorUnitOp 3 m a b (symElem m i j) =
      (if a = 0 then (m : ℂ) - (i + delta1 a - delta1 b) - (j + delta2 a - delta2 b)
        else if a = 1 then ((i + delta1 a - delta1 b : ℤ) : ℂ)
        else ((j + delta2 a - delta2 b : ℤ) : ℂ)) •
          symElem m (i + delta1 a - delta1 b) (j + delta2 a - delta2 b) := by
  let i' : ℤ := i + delta1 a - delta1 b; let j' : ℤ := j + delta2 a - delta2 b
  let F : ℤ → ℤ → Finset (Fin m → Fin 3) := fun p q => Finset.univ.filter fun w =>
    (wordProfile w 1 : ℤ) = p ∧ (wordProfile w 2 : ℤ) = q
  let G : Fin 3 → (Fin m → Fin 3) → Finset (Fin m) := fun c w => Finset.univ.filter (w · = c)
  rw [symElem_eq_sum_int m i j, symElem_eq_sum_int m i' j', map_sum]
  simp_rw [tensorUnitOp_tensorPowerBasis]
  change (∑ w ∈ F i j, ∑ s ∈ G b w, TauCeti.tensorPowerBasis ℂ 3 m (Function.update w s a)) = _
  rw [Finset.sum_sigma' (s := F i j) (t := G b)
    (f := fun w s => TauCeti.tensorPowerBasis ℂ 3 m (Function.update w s a))]
  have hbij : (∑ x ∈ (F i j).sigma (G b),
        TauCeti.tensorPowerBasis ℂ 3 m (Function.update x.1 x.2 a)) =
      ∑ y ∈ (F i' j').sigma (G a), TauCeti.tensorPowerBasis ℂ 3 m y.1 := by
    refine Finset.sum_bij (fun x _ => ⟨Function.update x.1 x.2 a, x.2⟩) ?_ ?_ ?_ fun _ _ => rfl
    · rintro ⟨w, s⟩ hxs; rw [Finset.mem_sigma] at hxs ⊢
      simp only [F, G, Finset.mem_filter, Finset.mem_univ, true_and] at hxs ⊢
      refine ⟨⟨?_, ?_⟩, by simp⟩
      · rw [wordProfile_update_int hab hxs.2 1, hxs.1.1]; simp [i', delta1, eq_comm]
      · rw [wordProfile_update_int hab hxs.2 2, hxs.1.2]; simp [j', delta2, eq_comm]
    · rintro ⟨w₁, s₁⟩ h1 ⟨w₂, s₂⟩ h2 heq; rw [Finset.mem_sigma] at h1 h2
      obtain rfl : s₁ = s₂ := by simpa using congrArg Sigma.snd heq
      have hupd : Function.update w₁ s₁ a = Function.update w₂ s₁ a := by
        simpa using congrArg Sigma.fst heq
      obtain rfl : w₁ = w₂ := funext fun t => by
        by_cases hts : t = s₁
        · subst hts; exact (Finset.mem_filter.mp h1.2).2.trans (Finset.mem_filter.mp h2.2).2.symm
        · simpa [hts] using congrFun hupd t
      rfl
    · rintro ⟨w', s⟩ hys; rw [Finset.mem_sigma] at hys
      simp only [F, G, Finset.mem_filter, Finset.mem_univ, true_and] at hys
      refine ⟨⟨Function.update w' s b, s⟩, ?_,
        Sigma.ext (by funext t; by_cases hts : t = s <;> simp [hts, hys.2]) HEq.rfl⟩
      rw [Finset.mem_sigma]; simp only [F, G, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_⟩, by simp⟩
      · rw [wordProfile_update_int hab.symm hys.2 1, hys.1.1]; simp [i', delta1, eq_comm]
      · rw [wordProfile_update_int hab.symm hys.2 2, hys.1.2]; simp [j', delta2, eq_comm]
  rw [hbij, ← Finset.sum_sigma' (s := F i' j') (t := G a)
    (f := fun w' _ => TauCeti.tensorPowerBasis ℂ 3 m w')]
  have hinner : ∀ w' ∈ F i' j', (∑ _s ∈ G a w', TauCeti.tensorPowerBasis ℂ 3 m w') =
      (if a = 0 then (m : ℂ) - i' - j' else if a = 1 then (i' : ℂ) else (j' : ℂ)) •
        TauCeti.tensorPowerBasis ℂ 3 m w' := by
    intro w' hw'; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hw'
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]; congr 1
    rw [show (G a w').card = wordProfile w' a from (wordProfile_def w' a).symm]
    have hsum : wordProfile w' 0 + wordProfile w' 1 + wordProfile w' 2 = m := by
      rw [← Fin.sum_univ_three, sum_wordProfile]
    fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      exact_mod_cast show (wordProfile w' 0 : ℤ) = (m : ℤ) - i' - j' by omega
    · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact_mod_cast hw'.1
    · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact_mod_cast hw'.2
  rw [Finset.sum_congr rfl hinner, ← Finset.smul_sum]
  congr 1; dsimp only [i', j']; split_ifs <;> push_cast <;> rfl

/-- `\label{thm:sl3_symmetrized}`: `ℰ_{01}(a_{i,j}) = (m - i - j + 1) a_{i-1,j}` for `i, j : ℤ`. -/
theorem tensorUnitOp_01_symElem (m : ℕ) (i j : ℤ) :
    tensorUnitOp 3 m 0 1 (symElem m i j) = ((m : ℂ) - i - j + 1) • symElem m (i - 1) j := by
  have h := tensorUnitOp_symElem_ne m (a := 0) (b := 1) (by decide) i j
  simp only [delta1, delta2, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, sub_zero] at h
  rw [h]; congr 1; push_cast; ring

/-- `\label{thm:sl3_symmetrized}`: `ℰ_{10}(a_{i,j}) = (i + 1) a_{i+1,j}` for `i, j : ℤ`. -/
theorem tensorUnitOp_10_symElem (m : ℕ) (i j : ℤ) :
    tensorUnitOp 3 m 1 0 (symElem m i j) = ((i : ℂ) + 1) • symElem m (i + 1) j := by
  have h := tensorUnitOp_symElem_ne m (a := 1) (b := 0) (by decide) i j
  simp only [delta1, delta2, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, sub_zero] at h
  rw [h]; congr 1; push_cast; ring

/-- `\label{thm:sl3_symmetrized}`: `ℰ_{02}(a_{i,j}) = (m - i - j + 1) a_{i,j-1}` for `i, j : ℤ`. -/
theorem tensorUnitOp_02_symElem (m : ℕ) (i j : ℤ) :
    tensorUnitOp 3 m 0 2 (symElem m i j) = ((m : ℂ) - i - j + 1) • symElem m i (j - 1) := by
  have h := tensorUnitOp_symElem_ne m (a := 0) (b := 2) (by decide) i j
  simp only [delta1, delta2, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, sub_zero] at h
  rw [h]; congr 1; push_cast; ring

/-- `\label{thm:sl3_symmetrized}`: `ℰ_{20}(a_{i,j}) = (j + 1) a_{i,j+1}` for `i, j : ℤ`. -/
theorem tensorUnitOp_20_symElem (m : ℕ) (i j : ℤ) :
    tensorUnitOp 3 m 2 0 (symElem m i j) = ((j : ℂ) + 1) • symElem m i (j + 1) := by
  have h := tensorUnitOp_symElem_ne m (a := 2) (b := 0) (by decide) i j
  simp only [delta1, delta2, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, sub_zero] at h
  rw [h]; congr 1; push_cast; ring

/-- `\label{thm:sl3_symmetrized}`: `ℰ_{12}(a_{i,j}) = (i + 1) a_{i+1,j-1}` for `i, j : ℤ`. -/
theorem tensorUnitOp_12_symElem (m : ℕ) (i j : ℤ) :
    tensorUnitOp 3 m 1 2 (symElem m i j) = ((i : ℂ) + 1) • symElem m (i + 1) (j - 1) := by
  have h := tensorUnitOp_symElem_ne m (a := 1) (b := 2) (by decide) i j
  simp only [delta1, delta2, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, sub_zero] at h
  rw [h]; congr 1; push_cast; ring

/-- `\label{thm:sl3_symmetrized}`: `ℰ_{21}(a_{i,j}) = (j + 1) a_{i-1,j+1}` for `i, j : ℤ`. -/
theorem tensorUnitOp_21_symElem (m : ℕ) (i j : ℤ) :
    tensorUnitOp 3 m 2 1 (symElem m i j) = ((j : ℂ) + 1) • symElem m (i - 1) (j + 1) := by
  have h := tensorUnitOp_symElem_ne m (a := 2) (b := 1) (by decide) i j
  simp only [delta1, delta2, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, sub_zero] at h
  rw [h]; congr 1; push_cast; ring

/-- `\label{thm:sl3_symmetrized}`: `H_1(a_{i,j}) = (m - 2 i - j) a_{i,j}` for `i, j : ℤ`. -/
theorem diagSlRep_sl3H1_symElem (m : ℕ) (i j : ℤ) :
    diagSlRep 3 m sl3H1 (symElem m i j) = ((m : ℂ) - 2 * i - j) • symElem m i j := by
  rw [symElem_eq_sum_int, map_sum, sl3H1_def]
  have hterm : ∀ w ∈ Finset.univ.filter (fun w : Fin m → Fin 3 =>
        (wordProfile w 1 : ℤ) = i ∧ (wordProfile w 2 : ℤ) = j),
      diagSlRep 3 m (slCartan 3 0) (TauCeti.tensorPowerBasis ℂ 3 m w) =
        ((m : ℂ) - 2 * i - j) • TauCeti.tensorPowerBasis ℂ 3 m w := fun w hw => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [diagSlRep_slCartan_tensorPowerBasis]; congr 1
    have hsum : wordProfile w 0 + wordProfile w 1 + wordProfile w 2 = m := by
      rw [← Fin.sum_univ_three, sum_wordProfile]
    simp only [Fin.val_zero, zero_add, Fin.mk_zero, Fin.mk_one, ← wordProfile_def]
    rw [show (wordProfile w 0 : ℂ) = (m : ℂ) - i - j from by
        exact_mod_cast show (wordProfile w 0 : ℤ) = (m : ℤ) - i - j by omega,
      show (wordProfile w 1 : ℂ) = i from by exact_mod_cast hw.1]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum]

/-- `\label{thm:sl3_symmetrized}`: `H_2(a_{i,j}) = (i - j) a_{i,j}` for `i, j : ℤ`. -/
theorem diagSlRep_sl3H2_symElem (m : ℕ) (i j : ℤ) :
    diagSlRep 3 m sl3H2 (symElem m i j) = ((i : ℂ) - j) • symElem m i j := by
  rw [symElem_eq_sum_int, map_sum, sl3H2_def]
  have hterm : ∀ w ∈ Finset.univ.filter (fun w : Fin m → Fin 3 =>
        (wordProfile w 1 : ℤ) = i ∧ (wordProfile w 2 : ℤ) = j),
      diagSlRep 3 m (slCartan 3 1) (TauCeti.tensorPowerBasis ℂ 3 m w) =
        ((i : ℂ) - j) • TauCeti.tensorPowerBasis ℂ 3 m w := fun w hw => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [diagSlRep_slCartan_tensorPowerBasis]; congr 1
    simp only [Fin.val_one, Nat.reduceAdd, Fin.mk_one, Fin.reduceFinMk, ← wordProfile_def]
    rw [show (wordProfile w 1 : ℂ) = i from by exact_mod_cast hw.1,
      show (wordProfile w 2 : ℂ) = j from by exact_mod_cast hw.2]
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum]

/-- The symmetrized subspace `𝒮_m^{(3)}` is `gl_3`-invariant. -/
theorem diagLieRep_mapsTo_symmetrizedSubspace (m : ℕ) (X : Matrix (Fin 3) (Fin 3) ℂ)
    {v : ⨂[ℂ]^m (Fin 3 → ℂ)} (hv : v ∈ symmetrizedSubspace m) :
    diagLieRep 3 m X v ∈ symmetrizedSubspace m := by
  rw [symmetrizedSubspace_eq_invariants, Representation.mem_invariants] at hv ⊢; intro σ
  have happ := LinearMap.congr_fun (commute_perm_diagLieRep 3 m σ X).eq v
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply] at happ; rw [happ, hv σ]

/-- The symmetrized subspace `𝒮_m^{(3)}` is `sl_3`-invariant. -/
theorem diagSlRep_mapsTo_symmetrizedSubspace (m : ℕ) (X : LieAlgebra.SpecialLinear.sl (Fin 3) ℂ)
    {v : ⨂[ℂ]^m (Fin 3 → ℂ)} (hv : v ∈ symmetrizedSubspace m) :
    diagSlRep 3 m X v ∈ symmetrizedSubspace m := by
  rw [diagSlRep_def]
  exact diagLieRep_mapsTo_symmetrizedSubspace m (X : Matrix (Fin 3) (Fin 3) ℂ) hv

end Symmetrized

/-! ### 3. Isomorphism with `Sym^m(ℂ^3)` (`§7.2`) -/

section SymmetricPowerIso

/-- The unordered 3-color tuple with multiplicities `(m - i - j, i, j)` for `i + j ≤ m`. -/
def symOfCounts (m i j : ℕ) (hij : i + j ≤ m) : Sym (Fin 3) m :=
  ⟨Multiset.replicate (m - i - j) 0 + Multiset.replicate i 1 + Multiset.replicate j 2, by
    simp only [Multiset.card_add, Multiset.card_replicate]; omega⟩

theorem symOfCounts_coe (m i j : ℕ) (hij : i + j ≤ m) :
    (symOfCounts m i j hij : Multiset (Fin 3)) =
      Multiset.replicate (m - i - j) 0 + Multiset.replicate i 1 + Multiset.replicate j 2 := (rfl)

@[simp] theorem count_symOfCounts_zero (m i j : ℕ) (hij : i + j ≤ m) :
    Multiset.count (0 : Fin 3) (symOfCounts m i j hij : Multiset (Fin 3)) = m - i - j := by
  simp [symOfCounts_coe, Multiset.count_replicate]

@[simp] theorem count_symOfCounts_one (m i j : ℕ) (hij : i + j ≤ m) :
    Multiset.count (1 : Fin 3) (symOfCounts m i j hij : Multiset (Fin 3)) = i := by
  simp [symOfCounts_coe, Multiset.count_replicate]

@[simp] theorem count_symOfCounts_two (m i j : ℕ) (hij : i + j ≤ m) :
    Multiset.count (2 : Fin 3) (symOfCounts m i j hij : Multiset (Fin 3)) = j := by
  simp [symOfCounts_coe, Multiset.count_replicate]

private lemma card_perm_stabilizer_wordProfile {m : ℕ} (u : Fin m → Fin 3) :
    Fintype.card {τ : Equiv.Perm (Fin m) // u ∘ τ = u} =
      (wordProfile u 0)! * (wordProfile u 1)! * (wordProfile u 2)! := by
  classical
  let Fib : Fin 3 → Type := fun a => {k : Fin m // u k = a}
  let e := Equiv.sigmaFiberEquiv u
  let eqv : {τ : Equiv.Perm (Fin m) // u ∘ τ = u} ≃ Π a : Fin 3, Equiv.Perm (Fib a) :=
    { toFun := fun ⟨τ, hτ⟩ a =>
        { toFun := fun ⟨k, hk⟩ => ⟨τ k, by simpa [hk] using congrFun hτ k⟩
          invFun := fun ⟨k, hk⟩ => ⟨τ.symm k, by simpa [hk] using (congrFun hτ (τ.symm k)).symm⟩
          left_inv := fun ⟨k, _⟩ => Subtype.ext (τ.symm_apply_apply k)
          right_inv := fun ⟨k, _⟩ => Subtype.ext (τ.apply_symm_apply k) }
      invFun := fun p => ⟨e.symm.trans ((Equiv.sigmaCongrRight p).trans e), funext fun k =>
        ((p (u k)) ⟨k, rfl⟩).2⟩
      left_inv := fun ⟨_, _⟩ => by ext k; simp [e, Equiv.sigmaFiberEquiv]
      right_inv := fun p => by ext a ⟨k, hk⟩; subst hk; simp [e, Equiv.sigmaFiberEquiv] }
  rw [Fintype.card_congr eqv, Fintype.card_pi]; simp only [Fintype.card_perm]
  simp_rw [fun a : Fin 3 => show Fintype.card (Fib a) = wordProfile u a by
    rw [wordProfile_def, Fintype.card_subtype], Fin.prod_univ_three]

private lemma card_perm_fiber_wordProfile {m : ℕ} {w u : Fin m → Fin 3}
    (h1 : wordProfile u 1 = wordProfile w 1) (h2 : wordProfile u 2 = wordProfile w 2) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => w ∘ σ = u).card =
      (wordProfile w 0)! * (wordProfile w 1)! * (wordProfile w 2)! := by
  obtain ⟨σ₀, hσ₀⟩ := exists_perm_of_wordProfile_eq h1.symm h2.symm
  have heqv : {σ : Equiv.Perm (Fin m) // w ∘ σ = u} ≃ {τ : Equiv.Perm (Fin m) // u ∘ τ = u} :=
    { toFun := fun ⟨σ, hσ⟩ => ⟨σ₀⁻¹ * σ, funext fun k => by simpa [← hσ₀] using congrFun hσ k⟩
      invFun := fun ⟨τ, hτ⟩ => ⟨σ₀ * τ, funext fun k => by simpa [← hσ₀] using congrFun hτ k⟩
      left_inv := fun ⟨σ, _⟩ => Subtype.ext (mul_inv_cancel_left σ₀ σ)
      right_inv := fun ⟨τ, _⟩ => Subtype.ext (inv_mul_cancel_left σ₀ τ) }
  rw [← Fintype.card_subtype, Fintype.card_congr heqv, card_perm_stabilizer_wordProfile,
    wordProfile_eq_of_one_two h1 h2]

/-- Explicit symmetrization of a symmetric-power basis vector `e_0^{c_0} e_1^{c_1} e_2^{c_2}`
under `SymmetricPower.toTensorPower`, giving `c_0! * c_1! * c_2! • a_{c_1, c_2}`. -/
theorem toTensorPower_symmetricPower_basis (m : ℕ) (s : Sym (Fin 3) m) :
    SymmetricPower.toTensorPower ℂ (Fin m) (Fin 3 → ℂ)
        ((Pi.basisFun ℂ (Fin 3)).symmetricPower m s) =
      (((Multiset.count 0 (s : Multiset (Fin 3)))! *
          (Multiset.count 1 (s : Multiset (Fin 3)))! *
          (Multiset.count 2 (s : Multiset (Fin 3)))! : ℕ) : ℂ) •
        symElem m (Multiset.count 1 (s : Multiset (Fin 3)))
          (Multiset.count 2 (s : Multiset (Fin 3))) := by
  obtain ⟨w, rfl⟩ := Sym.ofFn_surjective s
  have hc (a : Fin 3) : Multiset.count a (Sym.ofFn w : Multiset (Fin 3)) = wordProfile w a := by
    rw [Sym.count_coe_ofFn, wordProfile_def]
  rw [hc 0, hc 1, hc 2, Module.Basis.symmetricPower_apply, SymmetricPower.tprodOfSym_ofFn,
    SymmetricPower.toTensorPower_tprod]
  simp_rw [show ∀ σ : Equiv.Perm (Fin m), (⨂ₜ[ℂ] k : Fin m, Pi.basisFun ℂ (Fin 3) (w (σ k))) =
      TauCeti.tensorPowerBasis ℂ 3 m (w ∘ σ) from fun σ => by
    rw [TauCeti.tensorPowerBasis_apply]; congr 1; ext k; simp [Pi.basisFun_apply]]
  rw [← Finset.sum_fiberwise Finset.univ (fun σ : Equiv.Perm (Fin m) => w ∘ σ),
    ← Finset.sum_subset (Finset.filter_subset (fun u : Fin m → Fin 3 =>
      wordProfile u 1 = wordProfile w 1 ∧ wordProfile u 2 = wordProfile w 2) Finset.univ)]
  · have hfib : ∀ u ∈ Finset.univ.filter (fun u : Fin m → Fin 3 =>
          wordProfile u 1 = wordProfile w 1 ∧ wordProfile u 2 = wordProfile w 2),
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => w ∘ σ = u),
            TauCeti.tensorPowerBasis ℂ 3 m (w ∘ σ)) =
          (((wordProfile w 0)! * (wordProfile w 1)! * (wordProfile w 2)! : ℕ) : ℂ) •
            TauCeti.tensorPowerBasis ℂ 3 m u := fun u hu => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2],
        Finset.sum_const, Nat.cast_smul_eq_nsmul ℂ, card_perm_fiber_wordProfile hu.1 hu.2]
    rw [Finset.sum_congr rfl hfib, ← Finset.smul_sum]
    have hle : wordProfile w 1 + wordProfile w 2 ≤ m := by
      have hs : wordProfile w 0 + wordProfile w 1 + wordProfile w 2 = m := by
        rw [← Fin.sum_univ_three, sum_wordProfile]
      omega
    rw [symElem_of_nat hle]
  · intro u _ hnu; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnu
    have hemp : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => w ∘ σ = u) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun σ _ hσ =>
        hnu (hσ ▸ wordProfile_comp_perm w σ 1) (hσ ▸ wordProfile_comp_perm w σ 2)
    rw [hemp, Finset.sum_empty]

/-- Explicit symmetrization of `e_0^{m-i-j} e_1^i e_2^j` for `i + j ≤ m`. -/
theorem toTensorPower_symmetricPower_symOfCounts {m i j : ℕ} (hij : i + j ≤ m) :
    SymmetricPower.toTensorPower ℂ (Fin m) (Fin 3 → ℂ)
        ((Pi.basisFun ℂ (Fin 3)).symmetricPower m (symOfCounts m i j hij)) =
      (((m - i - j)! * i ! * j ! : ℕ) : ℂ) • symElem m i j := by
  simpa only [count_symOfCounts_zero, count_symOfCounts_one, count_symOfCounts_two] using
    toTensorPower_symmetricPower_basis m (symOfCounts m i j hij)

/-- Canonical `gl_3`-module Lie algebra homomorphism on `Sym^m(ℂ^3)` via the differential of
`TauCeti.symPowerRep`. -/
noncomputable def symPowerLieRep (m : ℕ) :
    Matrix (Fin 3) (Fin 3) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Sym[ℂ]^m(Fin 3 → ℂ)) :=
  (TauCeti.isPolynomialRep_symPowerRep 3 m).isRationalRep.differential

theorem symPowerLieRep_def (m : ℕ) : symPowerLieRep m =
    (TauCeti.isPolynomialRep_symPowerRep 3 m).isRationalRep.differential := (rfl)

/-- Canonical `sl_3`-module Lie algebra homomorphism on `Sym^m(ℂ^3)`. -/
noncomputable def symPowerSlRep (m : ℕ) :
    LieAlgebra.SpecialLinear.sl (Fin 3) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Sym[ℂ]^m(Fin 3 → ℂ)) :=
  (symPowerLieRep m).comp (LieAlgebra.SpecialLinear.sl (Fin 3) ℂ).incl

theorem symPowerSlRep_def (m : ℕ) : symPowerSlRep m =
    (symPowerLieRep m).comp (LieAlgebra.SpecialLinear.sl (Fin 3) ℂ).incl := (rfl)

/-- Restricted `gl_3`-action on `𝒮_m^{(3)}`. -/
noncomputable def symmetrizedLieRep (m : ℕ) :
    Matrix (Fin 3) (Fin 3) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (symmetrizedSubspace m) where
  toFun X := (diagLieRep 3 m X).restrict (fun _ hv => diagLieRep_mapsTo_symmetrizedSubspace m X hv)
  map_add' _ _ := by ext ⟨v, hv⟩; simp [LinearMap.restrict_apply]
  map_smul' _ _ := by ext ⟨v, hv⟩; simp [LinearMap.restrict_apply]
  map_lie' {X Y} := by
    ext ⟨v, hv⟩
    simpa [Ring.lie_def, Module.End.mul_eq_comp, LinearMap.restrict_apply] using
      LinearMap.congr_fun ((diagLieRep 3 m).map_lie (x := X) (y := Y)) v

@[simp] theorem symmetrizedLieRep_apply_coe (m : ℕ) (X : Matrix (Fin 3) (Fin 3) ℂ)
    (v : symmetrizedSubspace m) : (symmetrizedLieRep m X v : ⨂[ℂ]^m (Fin 3 → ℂ)) =
      diagLieRep 3 m X (v : ⨂[ℂ]^m (Fin 3 → ℂ)) := by simp [symmetrizedLieRep]

/-- Restricted `sl_3`-action on `𝒮_m^{(3)}`. -/
noncomputable def symmetrizedSlRep (m : ℕ) :
    LieAlgebra.SpecialLinear.sl (Fin 3) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (symmetrizedSubspace m) :=
  (symmetrizedLieRep m).comp (LieAlgebra.SpecialLinear.sl (Fin 3) ℂ).incl

@[simp] theorem symmetrizedSlRep_apply_coe (m : ℕ) (X : LieAlgebra.SpecialLinear.sl (Fin 3) ℂ)
    (v : symmetrizedSubspace m) : (symmetrizedSlRep m X v : ⨂[ℂ]^m (Fin 3 → ℂ)) =
      diagSlRep 3 m X (v : ⨂[ℂ]^m (Fin 3 → ℂ)) := by
  rw [diagSlRep_def]; exact symmetrizedLieRep_apply_coe m (X : Matrix (Fin 3) (Fin 3) ℂ) v

/-- `SymmetricPower.toTensorPower` intertwines `symPowerLieRep m` with `diagLieRep 3 m`. -/
theorem toTensorPower_map_symPowerLieRep (m : ℕ) (X : Matrix (Fin 3) (Fin 3) ℂ)
    (p : Sym[ℂ]^m(Fin 3 → ℂ)) :
    SymmetricPower.toTensorPower ℂ (Fin m) (Fin 3 → ℂ) (symPowerLieRep m X p) =
      diagLieRep 3 m X (SymmetricPower.toTensorPower ℂ (Fin m) (Fin 3 → ℂ) p) := by
  have hint : Representation.IsIntertwiningMap (TauCeti.symPowerRep ℂ 3 m)
      (TauCeti.tensorPowerRep ℂ 3 m) (SymmetricPower.toTensorPower ℂ (Fin m) (Fin 3 → ℂ)) := by
    rw [← TauCeti.symPowerToTensorPower_toLinearMap]
    exact ⟨(TauCeti.symPowerToTensorPower ℂ 3 m).isIntertwining⟩
  have hsym := (TauCeti.isPolynomialRep_symPowerRep 3 m).isRationalRep
  have hten := (TauCeti.isPolynomialRep_tensorPowerRep 3 m).isRationalRep
  have hd := (hsym.isIntertwiningMap_iff_forall_map_differential hten
    (SymmetricPower.toTensorPower ℂ (Fin m) (Fin 3 → ℂ))).mp hint X p
  rwa [← symPowerLieRep_def, ← diagLieRep_eq_differential_tensorPowerRep] at hd

/-- The range of `SymmetricPower.toTensorPower ℂ (Fin m) (Fin 3 → ℂ)` is `𝒮_m^{(3)}`. -/
theorem range_toTensorPower_eq_symmetrizedSubspace (m : ℕ) :
    LinearMap.range (SymmetricPower.toTensorPower ℂ (Fin m) (Fin 3 → ℂ)) =
      symmetrizedSubspace m := by
  have hm : IsUnit ((m ! : ℕ) : ℂ) := IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  have hm' : IsUnit (((Fintype.card (Fin m))! : ℕ) : ℂ) := by simpa [Fintype.card_fin] using hm
  rw [SymmetricPower.range_toTensorPower_eq_span hm', ← TauCeti.invariants_permTensorAction hm]
  exact (symmetrizedSubspace_eq_invariants m).symm

/-- `gl_3`-module isomorphism `𝒮_m^{(3)} ≃ Sym^m(ℂ^3)` whose inverse is
`SymmetricPower.toTensorPower`. -/
noncomputable def symmetrizedGlEquivSymPower (m : ℕ) :
    let _ := LieRingModule.compLieHom (symmetrizedSubspace m) (symmetrizedLieRep m)
    let _ := LieRingModule.compLieHom (Sym[ℂ]^m(Fin 3 → ℂ)) (symPowerLieRep m)
    symmetrizedSubspace m ≃ₗ⁅ℂ, Matrix (Fin 3) (Fin 3) ℂ⁆ Sym[ℂ]^m(Fin 3 → ℂ) :=
  let hm : IsUnit (((Fintype.card (Fin m))! : ℕ) : ℂ) :=
    IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (by rw [Fintype.card_fin]; exact Nat.factorial_ne_zero m))
  let hinj := SymmetricPower.toTensorPower_injective (R := ℂ) (ι := Fin m) (M := Fin 3 → ℂ) hm
  let e : Sym[ℂ]^m(Fin 3 → ℂ) ≃ₗ[ℂ] symmetrizedSubspace m :=
    (LinearEquiv.ofInjective (SymmetricPower.toTensorPower ℂ (Fin m) (Fin 3 → ℂ)) hinj).trans
      (LinearEquiv.ofEq _ _ (range_toTensorPower_eq_symmetrizedSubspace m))
  let _ := LieRingModule.compLieHom (symmetrizedSubspace m) (symmetrizedLieRep m)
  let _ := LieRingModule.compLieHom (Sym[ℂ]^m(Fin 3 → ℂ)) (symPowerLieRep m)
  { e.symm with
    map_lie' := fun {X v} => by
      apply hinj
      have he (p : Sym[ℂ]^m(Fin 3 → ℂ)) :
          (e p : ⨂[ℂ]^m (Fin 3 → ℂ)) = SymmetricPower.toTensorPower ℂ (Fin m) (Fin 3 → ℂ) p := rfl
      have hv : (e (e.symm (symmetrizedLieRep m X v)) : ⨂[ℂ]^m (Fin 3 → ℂ)) =
          (symmetrizedLieRep m X v : ⨂[ℂ]^m (Fin 3 → ℂ)) := by rw [LinearEquiv.apply_symm_apply]
      change SymmetricPower.toTensorPower ℂ (Fin m) (Fin 3 → ℂ)
          (e.symm (symmetrizedLieRep m X v)) =
        SymmetricPower.toTensorPower ℂ (Fin m) (Fin 3 → ℂ) (symPowerLieRep m X (e.symm v))
      rw [← he, hv, symmetrizedLieRep_apply_coe, toTensorPower_map_symPowerLieRep,
        ← he, LinearEquiv.apply_symm_apply] }

/-- **Section 7.2 Theorem**: As an `sl_3`-module, `𝒮_m^{(3)} ≅ Sym^m(ℂ^3)`. -/
noncomputable def symmetrizedEquivSymPower (m : ℕ) :
    let _ := LieRingModule.compLieHom (symmetrizedSubspace m) (symmetrizedSlRep m)
    let _ := LieRingModule.compLieHom (Sym[ℂ]^m(Fin 3 → ℂ)) (symPowerSlRep m)
    symmetrizedSubspace m ≃ₗ⁅ℂ, LieAlgebra.SpecialLinear.sl (Fin 3) ℂ⁆ Sym[ℂ]^m(Fin 3 → ℂ) :=
  let g := symmetrizedGlEquivSymPower m
  let _ := LieRingModule.compLieHom (symmetrizedSubspace m) (symmetrizedSlRep m)
  let _ := LieRingModule.compLieHom (Sym[ℂ]^m(Fin 3 → ℂ)) (symPowerSlRep m)
  { (let _ := LieRingModule.compLieHom (symmetrizedSubspace m) (symmetrizedLieRep m)
     let _ := LieRingModule.compLieHom (Sym[ℂ]^m(Fin 3 → ℂ)) (symPowerLieRep m)
     g.toLinearEquiv) with
    map_lie' := fun {X v} => by
      let _ := LieRingModule.compLieHom (symmetrizedSubspace m) (symmetrizedLieRep m)
      let _ := LieRingModule.compLieHom (Sym[ℂ]^m(Fin 3 → ℂ)) (symPowerLieRep m)
      exact g.map_lie (X : Matrix (Fin 3) (Fin 3) ℂ) v }

theorem symmetrizedEquivSymPower_symm_apply_coe (m : ℕ) (p : Sym[ℂ]^m(Fin 3 → ℂ)) :
    let _ := LieRingModule.compLieHom (symmetrizedSubspace m) (symmetrizedSlRep m)
    let _ := LieRingModule.compLieHom (Sym[ℂ]^m(Fin 3 → ℂ)) (symPowerSlRep m)
    ((symmetrizedEquivSymPower m).symm p : ⨂[ℂ]^m (Fin 3 → ℂ)) =
      SymmetricPower.toTensorPower ℂ (Fin m) (Fin 3 → ℂ) p := by
  unfold symmetrizedEquivSymPower symmetrizedGlEquivSymPower; rfl

/-- Explicit divided-power formula
`\Phi(a_{i,j}) = (m - i - j)!⁻¹ i!⁻¹ j!⁻¹ • e_0^{m-i-j} e_1^i e_2^j` (`§7.2`, lines 1627–1634). -/
theorem symmetrizedEquivSymPower_symElem {m i j : ℕ} (hij : i + j ≤ m) :
    symmetrizedEquivSymPower m ⟨symElem m i j, symElem_mem_symmetrizedSubspace hij⟩ =
      ((((m - i - j)! : ℂ)⁻¹ * (i ! : ℂ)⁻¹ * (j ! : ℂ)⁻¹) : ℂ) •
        (Pi.basisFun ℂ (Fin 3)).symmetricPower m (symOfCounts m i j hij) := by
  let _ := LieRingModule.compLieHom (symmetrizedSubspace m) (symmetrizedSlRep m)
  let _ := LieRingModule.compLieHom (Sym[ℂ]^m(Fin 3 → ℂ)) (symPowerSlRep m)
  apply (symmetrizedEquivSymPower m).symm.injective
  rw [LieModuleEquiv.symm_apply_apply]; apply Subtype.ext
  rw [symmetrizedEquivSymPower_symm_apply_coe, map_smul, toTensorPower_symmetricPower_symOfCounts,
    smul_smul]; push_cast
  have hmul : (((m - i - j)! : ℂ)⁻¹ * (i ! : ℂ)⁻¹ * (j ! : ℂ)⁻¹) *
      (((m - i - j)! : ℂ) * (i ! : ℂ) * (j ! : ℂ)) = 1 := by
    field_simp [Nat.factorial_ne_zero]
  rw [hmul, one_smul]

/-- Divided-power check for `E_{01}` (`§7.2`, lines 1639–1670): `symPowerLieRep` sends
`\Phi(a_{i,j})` to `(m - i - j + 1) • \Phi(a_{i-1,j})` for all `i, j : ℤ`. -/
theorem symPowerLieRep_01_symmetrizedEquiv (m : ℕ) (i j : ℤ) :
    symPowerLieRep m (matrixUnit 3 0 1)
        (symmetrizedEquivSymPower m ⟨symElem m i j, symElem_int_mem_symmetrizedSubspace m i j⟩) =
      ((m : ℂ) - i - j + 1) •
        symmetrizedEquivSymPower m
          ⟨symElem m (i - 1) j, symElem_int_mem_symmetrizedSubspace m (i - 1) j⟩ := by
  let _ := LieRingModule.compLieHom (symmetrizedSubspace m) (symmetrizedLieRep m)
  let _ := LieRingModule.compLieHom (Sym[ℂ]^m(Fin 3 → ℂ)) (symPowerLieRep m)
  set v : symmetrizedSubspace m := ⟨symElem m i j, symElem_int_mem_symmetrizedSubspace m i j⟩
  have hlie := (symmetrizedGlEquivSymPower m).map_lie (matrixUnit 3 0 1) v
  change symmetrizedGlEquivSymPower m (symmetrizedLieRep m (matrixUnit 3 0 1) v) =
    symPowerLieRep m (matrixUnit 3 0 1) (symmetrizedGlEquivSymPower m v) at hlie
  have hsub : symmetrizedLieRep m (matrixUnit 3 0 1) v = ((m : ℂ) - i - j + 1) •
      ⟨symElem m (i - 1) j, symElem_int_mem_symmetrizedSubspace m (i - 1) j⟩ := by
    apply Subtype.ext
    rw [symmetrizedLieRep_apply_coe, SetLike.val_smul, ← tensorUnitOp_def, tensorUnitOp_01_symElem]
  change symPowerLieRep m (matrixUnit 3 0 1) (symmetrizedGlEquivSymPower m v) = _
  rw [← hlie, hsub, map_smul]; rfl

end SymmetricPowerIso

end Papers.arxiv_2607_13208
