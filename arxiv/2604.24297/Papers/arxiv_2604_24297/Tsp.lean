module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Schwiering, Timo Ziegler, Lennart
   Binkowski, Benjamin Sambale, "Exhaustive and feasible parametrisation with applications to
   the travelling salesperson problem", arXiv:2604.24297, https://arxiv.org/abs/2604.24297.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24297.AncillaCircuit
public import Papers.arxiv_2604_24297.BinaryInsertion
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-!
# Travelling Salesperson Problem Encodings, Objectives, and Swap Representations

This module formalizes Section 3.1 (`subsection:TSP`, `main.tex:279-320`), Section 3.2
(`main.tex:324-331`), and the multi-qubit swap representations from Sections 5.1–5.2
(`main.tex:588-599, 635-650, 737-745`, Equations 5 and 8) of Schwiering, Ziegler, Binkowski,
and Sambale (`arXiv:2604.24297`).

## Main definitions

* `Papers.arxiv_2604_24297.rowMajorEquiv`, `Papers.arxiv_2604_24297.colMajorEquiv`:
  row-major (`(i, k) ↦ i · r + k`) and column-major (`(i, k) ↦ k · n + i`) qubit layouts.
* `Papers.arxiv_2604_24297.encodePerm`, `Papers.arxiv_2604_24297.subregisterFeasible`,
  `Papers.arxiv_2604_24297.subregisterMulAction`, `Papers.arxiv_2604_24297.subregisterRep`:
  generic `n`-subregister TSP encoding of width `r`, sharply transitive `S_n`-action, and
  multi-qubit unitary representation.
* `Papers.arxiv_2604_24297.oneHotCityEnc`, `Papers.arxiv_2604_24297.oneHotFeasible`:
  the twofold one-hot `n²`-qubit encoding (`main.tex:286-299`).
* `Papers.arxiv_2604_24297.binaryCityEnc`, `Papers.arxiv_2604_24297.decodeBinary`,
  `Papers.arxiv_2604_24297.binaryFeasible`: the compact `n ⌈log₂ n⌉`-qubit encoding
  (`main.tex:301-310, 327-328, 597`).
* `Papers.arxiv_2604_24297.TspInstance`, `Papers.arxiv_2604_24297.tourCost`,
  `Papers.arxiv_2604_24297.oneHotObjective`, `Papers.arxiv_2604_24297.reducedOneHotObjective`:
  TSP instances and quadratic objectives (`main.tex:281-292, 313-319`).

## Main results

* `Papers.arxiv_2604_24297.oneHotFeasible_iff_permMatrix`: feasible `n²`-bit strings are
  precisely permutation matrices (`main.tex:296-299`).
* `Papers.arxiv_2604_24297.binaryFeasible_iff_perm`: feasible `n ⌈log₂ n⌉`-bit strings are
  precisely those whose decoded subregisters form a permutation of `Fin n` (`main.tex:306-308`).
* `Papers.arxiv_2604_24297.hammingWeight_oneHot_id`: the identity permutation in the
  `n²`-encoding has Hamming weight `n` (`main.tex:595-596`).
* `Papers.arxiv_2604_24297.subregisterRep_swap_eq_prod_swaps`: Equation (5)
  (`equation:TranspositionRepresentation`, `main.tex:644`), each transposition acts as `r`
  disjoint `SWAP` gates.
* `Papers.arxiv_2604_24297.subregisterRep_binaryShiftPerm_eq_prod_swaps`: Equation (8)
  (`equation:InvolutionRepresentation`, `main.tex:742`), each `π_ℓ` acts as
  `r · min(n - 2^{ℓ - 1}, 2^{ℓ - 1})` disjoint `SWAP` gates.
* `Papers.arxiv_2604_24297.oneHotObjective_encodePerm`,
  `Papers.arxiv_2604_24297.reducedOneHotObjective_encodePerm`: exact agreement of the
  quadratic objectives with `tourCost`.
-/

public section

namespace Papers.arxiv_2604_24297

open Cslib.Quantum Matrix

/-! ### Row-major and column-major qubit layouts -/

/-- Row-major layout `Fin n × Fin r ≃ Fin (n * r)` sending `(i, k)` to `i * r + k`
(`main.tex:640, 644, 742`). -/
def rowMajorEquiv (n r : ℕ) : Fin n × Fin r ≃ Fin (n * r) :=
  finProdFinEquiv

/-- Column-major layout `Fin n × Fin r ≃ Fin (n * r)` sending `(i, k)` to `k * n + i`
(`main.tex:647`), so adjacent subregisters `(i, k)` and `(i + 1, k)` occupy nearest-neighbour
qubits along the `n * r`-qubit chain. -/
def colMajorEquiv (n r : ℕ) : Fin n × Fin r ≃ Fin (n * r) :=
  (Equiv.prodComm (Fin n) (Fin r)).trans
    (finProdFinEquiv.trans (Fin.castOrderIso (Nat.mul_comm r n)).toEquiv)

@[simp] theorem colMajorEquiv_val (n r : ℕ) (i : Fin n) (k : Fin r) :
    (colMajorEquiv n r (i, k)).val = k.val * n + i.val := by
  simp [colMajorEquiv, finProdFinEquiv]
  ring

/-- In column-major layout, bit `k` of subregisters `i` and `i + 1` are adjacent qubits `q` and
`q + 1` (`main.tex:647`). -/
theorem colMajorEquiv_adj_val {n r : ℕ} (i : Fin (n - 1)) (k : Fin r) :
    (colMajorEquiv n r (⟨i.val + 1, by omega⟩, k)).val =
      (colMajorEquiv n r (⟨i.val, by omega⟩, k)).val + 1 := by
  simp only [colMajorEquiv_val]
  omega

/-! ### Generic `n`-subregister encoding and sharply transitive `S_n`-action -/

/-- Encode a permutation `σ ∈ S_n` into an `(n * r)`-bit string by placing the `r`-bit encoding
`enc (σ t)` of city `σ t` into time-slot subregister `t` (`main.tex:591`). -/
def encodePerm {n r : ℕ} (enc : Fin n ↪ (Fin r → Bool))
    (layout : Fin n × Fin r ≃ Fin (n * r)) (σ : Equiv.Perm (Fin n)) :
    Fin (n * r) → Bool :=
  fun q => enc (σ (layout.symm q).1) (layout.symm q).2

@[simp] theorem encodePerm_layout {n r : ℕ} (enc : Fin n ↪ (Fin r → Bool))
    (layout : Fin n × Fin r ≃ Fin (n * r)) (σ : Equiv.Perm (Fin n)) (t : Fin n) (k : Fin r) :
    encodePerm enc layout σ (layout (t, k)) = enc (σ t) k := by
  simp [encodePerm]

/-- `encodePerm enc layout` is injective whenever `enc` is injective. -/
theorem encodePerm_injective {n r : ℕ} (enc : Fin n ↪ (Fin r → Bool))
    (layout : Fin n × Fin r ≃ Fin (n * r)) :
    Function.Injective (encodePerm enc layout) := by
  intro σ₁ σ₂ h
  ext t
  have hsub : enc (σ₁ t) = enc (σ₂ t) := by
    funext k
    have hk := congrFun h (layout (t, k))
    simpa [encodePerm_layout] using hk
  exact congrArg Fin.val (enc.injective hsub)

/-- The feasible set `F ⊆ {0, 1}^{n * r}` associated to a city encoding `enc` and layout
(`main.tex:591`). -/
def subregisterFeasible {n r : ℕ} (enc : Fin n ↪ (Fin r → Bool))
    (layout : Fin n × Fin r ≃ Fin (n * r)) : Set (Fin (n * r) → Bool) :=
  Set.range (encodePerm enc layout)

/-- Membership characterization for `subregisterFeasible enc layout`. -/
theorem mem_subregisterFeasible_iff {n r : ℕ} {enc : Fin n ↪ (Fin r → Bool)}
    {layout : Fin n × Fin r ≃ Fin (n * r)} {x : Fin (n * r) → Bool} :
    x ∈ subregisterFeasible enc layout ↔ ∃ σ : Equiv.Perm (Fin n), encodePerm enc layout σ = x :=
  Iff.rfl

/-- Every encoded permutation lies in `subregisterFeasible enc layout`. -/
theorem encodePerm_mem_subregisterFeasible {n r : ℕ} (enc : Fin n ↪ (Fin r → Bool))
    (layout : Fin n × Fin r ≃ Fin (n * r)) (σ : Equiv.Perm (Fin n)) :
    encodePerm enc layout σ ∈ subregisterFeasible enc layout :=
  ⟨σ, rfl⟩

/-- Bijection `ε : S_n ≃ F` between `S_n` and the feasible bit strings (`main.tex:591`). -/
noncomputable def subregisterEquivPerm {n r : ℕ} (enc : Fin n ↪ (Fin r → Bool))
    (layout : Fin n × Fin r ≃ Fin (n * r)) :
    Equiv.Perm (Fin n) ≃ subregisterFeasible enc layout :=
  Equiv.ofInjective (encodePerm enc layout) (encodePerm_injective enc layout)

/-- Cardinality `|F| = n!` of the feasible set (`main.tex:299, 589`). -/
theorem card_subregisterFeasible {n r : ℕ} (enc : Fin n ↪ (Fin r → Bool))
    (layout : Fin n × Fin r ≃ Fin (n * r))
    [Fintype (subregisterFeasible enc layout)] :
    Fintype.card (subregisterFeasible enc layout) = n.factorial := by
  rw [← Fintype.card_congr (subregisterEquivPerm enc layout), Fintype.card_perm, Fintype.card_fin]

/-- Permuting the `n` subregisters by `σ ∈ S_n` acts as a permutation of the `n * r` qubit
indices (`main.tex:636-642`). -/
def subregisterPerm {n r : ℕ} (layout : Fin n × Fin r ≃ Fin (n * r))
    (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n * r)) :=
  Equiv.permCongr layout (Equiv.prodCongr σ (Equiv.refl (Fin r)))

@[simp] theorem subregisterPerm_apply {n r : ℕ} (layout : Fin n × Fin r ≃ Fin (n * r))
    (σ : Equiv.Perm (Fin n)) (t : Fin n) (k : Fin r) :
    subregisterPerm layout σ (layout (t, k)) = layout (σ t, k) := by
  simp [subregisterPerm]

/-- `subregisterPerm layout` is a group homomorphism `S_n →* Perm (Fin (n * r))`. -/
def subregisterPermHom {n r : ℕ} (layout : Fin n × Fin r ≃ Fin (n * r)) :
    Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n * r)) where
  toFun := subregisterPerm layout
  map_one' := by
    ext q
    obtain ⟨⟨t, k⟩, rfl⟩ := layout.surjective q
    simp
  map_mul' σ τ := by
    ext q
    obtain ⟨⟨t, k⟩, rfl⟩ := layout.surjective q
    simp

/-- Left action of `σ ∈ S_n` on `(n * r)`-bit strings by permuting time-slot subregisters:
`(σ · x)_{t, k} = x_{σ⁻¹ t, k}` (`main.tex:592, 636-639`). -/
def subregisterAct {n r : ℕ} (layout : Fin n × Fin r ≃ Fin (n * r))
    (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n * r) → Bool) where
  toFun x q := x ((subregisterPerm layout σ)⁻¹ q)
  invFun x q := x (subregisterPerm layout σ q)
  left_inv x := by
    funext q
    simp
  right_inv x := by
    funext q
    simp

theorem subregisterAct_one {n r : ℕ} (layout : Fin n × Fin r ≃ Fin (n * r)) :
    subregisterAct layout 1 = 1 := by
  ext x q
  obtain ⟨⟨t, k⟩, rfl⟩ := layout.surjective q
  change x ((subregisterPermHom layout 1)⁻¹ (layout (t, k))) = x (layout (t, k))
  simp

theorem subregisterAct_mul {n r : ℕ} (layout : Fin n × Fin r ≃ Fin (n * r))
    (σ τ : Equiv.Perm (Fin n)) :
    subregisterAct layout (σ * τ) = subregisterAct layout σ * subregisterAct layout τ := by
  ext x q
  change x ((subregisterPermHom layout (σ * τ))⁻¹ q) =
    x ((subregisterPermHom layout τ)⁻¹ ((subregisterPermHom layout σ)⁻¹ q))
  rw [map_mul, _root_.mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply]

/-- On encoded permutations, `subregisterAct layout σ (encodePerm π) = encodePerm (π * σ⁻¹)`. -/
theorem subregisterAct_encodePerm {n r : ℕ} (enc : Fin n ↪ (Fin r → Bool))
    (layout : Fin n × Fin r ≃ Fin (n * r)) (σ π : Equiv.Perm (Fin n)) :
    subregisterAct layout σ (encodePerm enc layout π) = encodePerm enc layout (π * σ⁻¹) := by
  funext q
  obtain ⟨⟨t, k⟩, rfl⟩ := layout.surjective q
  change encodePerm enc layout π ((subregisterPerm layout σ)⁻¹ (layout (t, k))) =
    encodePerm enc layout (π * σ⁻¹) (layout (t, k))
  have hinv : (subregisterPerm layout σ)⁻¹ (layout (t, k)) = layout (σ⁻¹ t, k) := by
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    simp [subregisterPerm_apply]
  rw [hinv, encodePerm_layout, encodePerm_layout]
  rfl

/-- `S_n` acts on `subregisterFeasible enc layout` via subregister permutation (`main.tex:592`). -/
@[instance_reducible] def subregisterMulAction {n r : ℕ} (enc : Fin n ↪ (Fin r → Bool))
    (layout : Fin n × Fin r ≃ Fin (n * r)) :
    MulAction (Equiv.Perm (Fin n)) (subregisterFeasible enc layout) where
  smul σ x := ⟨subregisterAct layout σ x.1, by
    obtain ⟨π, hπ⟩ := x.2
    refine ⟨π * σ⁻¹, ?_⟩
    rw [← hπ, subregisterAct_encodePerm]⟩
  one_smul x := by
    apply Subtype.ext
    change subregisterAct layout 1 x.1 = x.1
    rw [subregisterAct_one]
    rfl
  mul_smul σ τ x := by
    apply Subtype.ext
    change subregisterAct layout (σ * τ) x.1 = subregisterAct layout σ (subregisterAct layout τ x.1)
    rw [subregisterAct_mul]
    rfl

/-- The subregister action of `S_n` on `subregisterFeasible enc layout` is transitive
(`main.tex:592, 638`). -/
theorem subregisterMulAction_isPretransitive {n r : ℕ} (enc : Fin n ↪ (Fin r → Bool))
    (layout : Fin n × Fin r ≃ Fin (n * r)) :
    @MulAction.IsPretransitive (Equiv.Perm (Fin n)) (subregisterFeasible enc layout)
      (subregisterMulAction enc layout).toSMul := by
  let _ := subregisterMulAction enc layout
  refine ⟨fun x y => ?_⟩
  obtain ⟨π₁, hπ₁⟩ := x.2
  obtain ⟨π₂, hπ₂⟩ := y.2
  refine ⟨π₂⁻¹ * π₁, ?_⟩
  apply Subtype.ext
  change subregisterAct layout (π₂⁻¹ * π₁) x.1 = y.1
  rw [← hπ₁, ← hπ₂, subregisterAct_encodePerm, _root_.mul_inv_rev, inv_inv, mul_inv_cancel_left]

/-- Multi-qubit unitary representation of `σ ∈ S_n` on `n * r` qubits by permuting subregisters
(`main.tex:636-644`). -/
noncomputable def subregisterRep {n r : ℕ} (layout : Fin n × Fin r ≃ Fin (n * r))
    (σ : Equiv.Perm (Fin n)) : unitaryGroup (Fin (n * r) → Bool) ℂ :=
  Gate.ofPerm (subregisterAct layout σ)

theorem subregisterRep_mul {n r : ℕ} (layout : Fin n × Fin r ≃ Fin (n * r))
    (σ τ : Equiv.Perm (Fin n)) :
    subregisterRep layout (σ * τ) = subregisterRep layout σ * subregisterRep layout τ := by
  rw [subregisterRep, subregisterAct_mul, gate_ofPerm_mul]
  rfl

@[simp] theorem subregisterRep_one {n r : ℕ} (layout : Fin n × Fin r ≃ Fin (n * r)) :
    subregisterRep layout 1 = 1 := by
  rw [subregisterRep, subregisterAct_one, gate_ofPerm_one]

/-- `subregisterRep layout σ` is an involution whenever `σ` is an involution. -/
theorem subregisterRep_mul_self {n r : ℕ} (layout : Fin n × Fin r ≃ Fin (n * r))
    {σ : Equiv.Perm (Fin n)} (hσ : σ * σ = 1) :
    subregisterRep layout σ * subregisterRep layout σ = 1 := by
  rw [← subregisterRep_mul, hσ, subregisterRep_one]

/-- `subregisterRep layout σ` agrees on feasible basis states with `subregisterMulAction`. -/
theorem subregisterRep_eval_ket {n r : ℕ} (enc : Fin n ↪ (Fin r → Bool))
    (layout : Fin n × Fin r ≃ Fin (n * r)) (σ : Equiv.Perm (Fin n))
    (x : subregisterFeasible enc layout) :
    unitaryEquiv (subregisterRep layout σ) (ket x.1) =
      ket ((subregisterMulAction enc layout).smul σ x).1 := by
  rw [subregisterRep, unitaryEquiv_ofPerm_ket]
  rfl

/-! ### Decomposition into disjoint `SWAP` gates (Equations 5 and 8) -/

/-- The circuit of `r` disjoint `SWAP` gates swapping subregister `i` and subregister `j`
(`equation:TranspositionRepresentation`, `main.tex:644`). -/
noncomputable def subregisterSwapCircuit {n r : ℕ} (layout : Fin n × Fin r ≃ Fin (n * r))
    (i j : Fin n) (hij : i ≠ j) : Circuit (n * r) :=
  (List.finRange r).map fun k =>
    placedSwap (layout (i, k)) (layout (j, k))
      (fun h => hij (congrArg Prod.fst (layout.injective h)))

/-- The circuit of `r` Fredkin (`CSWAP`) gates controlled on ancilla `Fin.last (n * r)` swapping
subregisters `i` and `j` (`main.tex:649`). -/
noncomputable def subregisterFredkinCircuit {n r : ℕ} (layout : Fin n × Fin r ≃ Fin (n * r))
    (i j : Fin n) (hij : i ≠ j) : Circuit (n * r + 1) :=
  (List.finRange r).map fun k =>
    placedFredkin (Fin.last (n * r))
      (layout (i, k)).castSucc
      (layout (j, k)).castSucc
      (Fin.castSucc_ne_last _).symm
      (Fin.castSucc_ne_last _).symm
      (fun h => hij (congrArg Prod.fst (layout.injective (Fin.castSucc_injective _ h))))

/-- **Equation (5) (`equation:TranspositionRepresentation`, `main.tex:644`):**
the unitary representation of any transposition `τ_{i, j} ∈ S_n` equals the `r`-fold product of
disjoint `SWAP` gates between subregisters `i` and `j`. -/
theorem subregisterSwapCircuit_matrix {n r : ℕ} (layout : Fin n × Fin r ≃ Fin (n * r))
    (i j : Fin n) (hij : i ≠ j) :
    (subregisterSwapCircuit layout i j hij).matrix =
      subregisterRep layout (Equiv.swap i j) := by
  have hfold : ∀ (l : List (Fin r)) (_hl : l.Nodup) (x : Fin (n * r) → Bool),
      Circuit.eval (l.map fun k =>
          placedSwap (layout (i, k)) (layout (j, k))
            (fun h => hij (congrArg Prod.fst (layout.injective h)))) (ket x) =
        ket (fun q =>
          if (layout.symm q).2 ∈ l then
            x (layout (Equiv.swap i j (layout.symm q).1, (layout.symm q).2))
          else x q) := by
    intro l
    induction l with
    | nil =>
      intro _ x
      simp
    | cons a l ih =>
      intro hl x
      rw [List.nodup_cons] at hl
      rw [List.map_cons, Circuit.eval_cons, placedSwap_eval_ket, ih hl.2]
      congr 1
      funext q
      obtain ⟨⟨t, k⟩, rfl⟩ := layout.surjective q
      simp only [Equiv.symm_apply_apply, Function.comp_apply]
      by_cases hkl : k ∈ l
      · have hka : k ≠ a := fun h => hl.1 (h ▸ hkl)
        have hmem : k ∈ a :: l := List.mem_cons_of_mem a hkl
        have hne1 : layout (Equiv.swap i j t, k) ≠ layout (i, a) :=
          fun h => hka (congrArg Prod.snd (layout.injective h))
        have hne2 : layout (Equiv.swap i j t, k) ≠ layout (j, a) :=
          fun h => hka (congrArg Prod.snd (layout.injective h))
        simp only [hkl, hmem, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · by_cases hka : k = a
        · subst hka
          have hmem : k ∈ k :: l := List.mem_cons_self
          simp only [hkl, hmem, ↓reduceIte]
          by_cases hti : t = i
          · subst hti; simp
          · by_cases htj : t = j
            · subst htj; simp
            · have hne1 : layout (t, k) ≠ layout (i, k) :=
                fun h => hti (congrArg Prod.fst (layout.injective h))
              have hne2 : layout (t, k) ≠ layout (j, k) :=
                fun h => htj (congrArg Prod.fst (layout.injective h))
              rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hti htj]
        · have hnot : k ∉ a :: l := by simp [hka, hkl]
          have hne1 : layout (t, k) ≠ layout (i, a) :=
            fun h => hka (congrArg Prod.snd (layout.injective h))
          have hne2 : layout (t, k) ≠ layout (j, a) :=
            fun h => hka (congrArg Prod.snd (layout.injective h))
          simp only [hkl, hnot, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  apply Subtype.ext
  ext y x
  have hket :
      (subregisterSwapCircuit layout i j hij).eval (ket x) =
        unitaryEquiv (subregisterRep layout (Equiv.swap i j)) (ket x) := by
    rw [subregisterSwapCircuit, hfold _ (List.nodup_finRange r), subregisterRep,
      unitaryEquiv_ofPerm_ket]
    congr 1
    funext q
    obtain ⟨⟨t, k⟩, rfl⟩ := layout.surjective q
    have hinv : (subregisterPerm layout (Equiv.swap i j))⁻¹ (layout (t, k)) =
        layout (Equiv.swap i j t, k) := by
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
      simp [subregisterPerm_apply]
    simp only [Equiv.symm_apply_apply, List.mem_finRange, ↓reduceIte]
    change x (layout (Equiv.swap i j t, k)) =
      x ((subregisterPerm layout (Equiv.swap i j))⁻¹ (layout (t, k)))
    rw [hinv]
  have hy := congrArg (fun ψ : Qubits (n * r) => ψ.ofLp y) hket
  simpa [Circuit.eval, unitaryEquiv_ket_ofLp] using hy

/-- The Fredkin circuit `subregisterFredkinCircuit` implements `C(subregisterRep (swap i j))`
(`main.tex:649`). -/
theorem subregisterFredkinCircuit_matrix {n r : ℕ} (layout : Fin n × Fin r ≃ Fin (n * r))
    (i j : Fin n) (hij : i ≠ j) :
    (subregisterFredkinCircuit layout i j hij).matrix =
      controlledAncilla (subregisterRep layout (Equiv.swap i j)) := by
  rw [← subregisterSwapCircuit_matrix layout i j hij]
  have hmap : ∀ l : List (Fin r),
      Circuit.matrix (l.map fun k =>
        placedFredkin (Fin.last (n * r)) (layout (i, k)).castSucc (layout (j, k)).castSucc
          (Fin.castSucc_ne_last _).symm (Fin.castSucc_ne_last _).symm
          (fun h => hij (congrArg Prod.fst (layout.injective (Fin.castSucc_injective _ h))))) =
      controlledAncilla (Circuit.matrix (l.map fun k =>
        placedSwap (layout (i, k)) (layout (j, k))
          (fun h => hij (congrArg Prod.fst (layout.injective h))))) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.map_cons, Circuit.matrix_cons, Circuit.matrix_cons, ih,
        controlledAncilla_mul]
      congr 1
      exact placedFredkin_matrix_eq_controlledAncilla (layout (i, a)) (layout (j, a))
        (fun h => hij (congrArg Prod.fst (layout.injective h)))
  exact hmap (List.finRange r)

/-- In column-major layout, the Fredkin circuit for an adjacency transposition `τ_i` respects the
star-augmented nearest-neighbour architecture `starAugmentedChain (n * r)` (`figure:Connectivity`,
`main.tex:647-687`). -/
theorem subregisterFredkinCircuit_colMajor_adj_respectsArch {n r : ℕ} (i : Fin (n - 1)) :
    RespectsArch (starAugmentedChain (n * r))
      (subregisterFredkinCircuit (colMajorEquiv n r)
        ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)) := by
  rw [respectsArch_iff]
  intro g hg a b hab
  rw [subregisterFredkinCircuit, List.mem_map] at hg
  obtain ⟨k, _, rfl⟩ := hg
  have hadj := colMajorEquiv_adj_val (r := r) i k
  set q1 := colMajorEquiv n r (⟨i.val, by omega⟩, k)
  set q2 := colMajorEquiv n r (⟨i.val + 1, by omega⟩, k)
  have hq1_lt : q1.val < n * r - 1 := by omega
  have hgate := placedFredkin_adj_respectsArch (m := n * r) ⟨q1.val, hq1_lt⟩
  have hq1_eq : (⟨q1.val, by omega⟩ : Fin (n * r)) = q1 := Fin.ext rfl
  have hq2_eq : (⟨q1.val + 1, by omega⟩ : Fin (n * r)) = q2 := Fin.ext hadj.symm
  have hge : placedFredkin (Fin.last (n * r))
      (⟨q1.val, by omega⟩ : Fin (n * r)).castSucc
      (⟨q1.val + 1, by omega⟩ : Fin (n * r)).castSucc
      (Fin.castSucc_ne_last _).symm
      (Fin.castSucc_ne_last _).symm
      (fun h => by have := congrArg Fin.val (Fin.castSucc_injective _ h); dsimp at this; omega) =
    placedFredkin (Fin.last (n * r)) q1.castSucc q2.castSucc
      (Fin.castSucc_ne_last _).symm (Fin.castSucc_ne_last _).symm
      (fun h => by
        have := congrArg Prod.fst ((colMajorEquiv n r).injective (Fin.castSucc_injective _ h))
        have := congrArg Fin.val this
        dsimp at this; omega) := by
    simp only [hq1_eq, hq2_eq]
  rw [hge] at hgate
  exact respectsArch_iff.mp hgate _ (List.mem_singleton_self _) a b hab

/-- **Equation (8) (`equation:InvolutionRepresentation`, `main.tex:742`):**
the circuit of `r * min (n - 2^k) (2^k)` disjoint `SWAP` gates representing
`binaryShiftPerm n k`. -/
noncomputable def binaryShiftSwapCircuit {n r : ℕ} (layout : Fin n × Fin r ≃ Fin (n * r))
    (k : Fin (Nat.clog 2 n)) : Circuit (n * r) :=
  (List.finRange (binaryShiftCount n k.val)).flatMap fun (j : Fin (binaryShiftCount n k.val)) =>
    have hs : 2 ^ k.val < n := (Nat.lt_clog_iff_pow_lt one_lt_two).mp k.isLt
    have hpos : 0 < 2 ^ k.val := Nat.two_pow_pos k.val
    have hm : binaryShiftCount n k.val ≤ n - 2 ^ k.val := min_le_left _ _
    have hj : j.val < binaryShiftCount n k.val := j.isLt
    have h2 : j.val + 2 ^ k.val < n := by omega
    subregisterSwapCircuit layout ⟨j.val, by omega⟩ ⟨j.val + 2 ^ k.val, h2⟩
      (fun h => by have := congrArg Fin.val h; dsimp at this; omega)

/-- The Fredkin circuit for `C(subregisterRep (binaryShiftPerm n k))`. -/
noncomputable def binaryShiftFredkinCircuit {n r : ℕ} (layout : Fin n × Fin r ≃ Fin (n * r))
    (k : Fin (Nat.clog 2 n)) : Circuit (n * r + 1) :=
  (List.finRange (binaryShiftCount n k.val)).flatMap fun (j : Fin (binaryShiftCount n k.val)) =>
    have hs : 2 ^ k.val < n := (Nat.lt_clog_iff_pow_lt one_lt_two).mp k.isLt
    have hpos : 0 < 2 ^ k.val := Nat.two_pow_pos k.val
    have hm : binaryShiftCount n k.val ≤ n - 2 ^ k.val := min_le_left _ _
    have hj : j.val < binaryShiftCount n k.val := j.isLt
    have h2 : j.val + 2 ^ k.val < n := by omega
    subregisterFredkinCircuit layout ⟨j.val, by omega⟩ ⟨j.val + 2 ^ k.val, h2⟩
      (fun h => by have := congrArg Fin.val h; dsimp at this; omega)

/-- Number of `SWAP` gates in `binaryShiftSwapCircuit` equals `r * min (n - 2^k) (2^k)`
(`main.tex:740-742`). -/
theorem binaryShiftSwapCircuit_length {n r : ℕ} (layout : Fin n × Fin r ≃ Fin (n * r))
    (k : Fin (Nat.clog 2 n)) :
    (binaryShiftSwapCircuit layout k).length = binaryShiftCount n k.val * r := by
  simp [binaryShiftSwapCircuit, subregisterSwapCircuit, List.length_flatMap]

/-- `binaryShiftSwapCircuit` realizes `subregisterRep layout (binaryShiftPerm n k)`
(`equation:InvolutionRepresentation`, `main.tex:742`). -/
theorem binaryShiftSwapCircuit_matrix {n r : ℕ} (layout : Fin n × Fin r ≃ Fin (n * r))
    (k : Fin (Nat.clog 2 n)) :
    (binaryShiftSwapCircuit layout k).matrix =
      subregisterRep layout (binaryShiftPerm n k) := by
  rw [binaryShiftPerm_eq_prod_swaps n k]
  have hprod : ∀ (l : List (Fin (binaryShiftCount n k.val))),
      Circuit.matrix (l.flatMap fun (j : Fin (binaryShiftCount n k.val)) =>
        have hs : 2 ^ k.val < n := (Nat.lt_clog_iff_pow_lt one_lt_two).mp k.isLt
        have hpos : 0 < 2 ^ k.val := Nat.two_pow_pos k.val
        have hm : binaryShiftCount n k.val ≤ n - 2 ^ k.val := min_le_left _ _
        have hj : j.val < binaryShiftCount n k.val := j.isLt
        have h2 : j.val + 2 ^ k.val < n := by omega
        subregisterSwapCircuit layout ⟨j.val, by omega⟩ ⟨j.val + 2 ^ k.val, h2⟩
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega)) =
      subregisterRep layout (l.reverse.map fun (j : Fin (binaryShiftCount n k.val)) =>
        have hs : 2 ^ k.val < n := (Nat.lt_clog_iff_pow_lt one_lt_two).mp k.isLt
        have hpos : 0 < 2 ^ k.val := Nat.two_pow_pos k.val
        have hm : binaryShiftCount n k.val ≤ n - 2 ^ k.val := min_le_left _ _
        have hj : j.val < binaryShiftCount n k.val := j.isLt
        have h2 : j.val + 2 ^ k.val < n := by omega
        Equiv.swap (⟨j.val, by omega⟩ : Fin n) (⟨j.val + 2 ^ k.val, h2⟩ : Fin n)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons, Circuit.matrix_append, ih, subregisterSwapCircuit_matrix,
        List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, subregisterRep_mul]
  exact hprod (List.finRange (binaryShiftCount n k.val))

/-- `binaryShiftFredkinCircuit` realizes `C(subregisterRep layout (binaryShiftPerm n k))`. -/
theorem binaryShiftFredkinCircuit_matrix {n r : ℕ} (layout : Fin n × Fin r ≃ Fin (n * r))
    (k : Fin (Nat.clog 2 n)) :
    (binaryShiftFredkinCircuit layout k).matrix =
      controlledAncilla (subregisterRep layout (binaryShiftPerm n k)) := by
  rw [← binaryShiftSwapCircuit_matrix layout k]
  have hmap : ∀ (l : List (Fin (binaryShiftCount n k.val))),
      Circuit.matrix (l.flatMap fun (j : Fin (binaryShiftCount n k.val)) =>
        have hs : 2 ^ k.val < n := (Nat.lt_clog_iff_pow_lt one_lt_two).mp k.isLt
        have hpos : 0 < 2 ^ k.val := Nat.two_pow_pos k.val
        have hm : binaryShiftCount n k.val ≤ n - 2 ^ k.val := min_le_left _ _
        have hj : j.val < binaryShiftCount n k.val := j.isLt
        have h2 : j.val + 2 ^ k.val < n := by omega
        subregisterFredkinCircuit layout ⟨j.val, by omega⟩ ⟨j.val + 2 ^ k.val, h2⟩
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega)) =
      controlledAncilla (Circuit.matrix (l.flatMap fun (j : Fin (binaryShiftCount n k.val)) =>
        have hs : 2 ^ k.val < n := (Nat.lt_clog_iff_pow_lt one_lt_two).mp k.isLt
        have hpos : 0 < 2 ^ k.val := Nat.two_pow_pos k.val
        have hm : binaryShiftCount n k.val ≤ n - 2 ^ k.val := min_le_left _ _
        have hj : j.val < binaryShiftCount n k.val := j.isLt
        have h2 : j.val + 2 ^ k.val < n := by omega
        subregisterSwapCircuit layout ⟨j.val, by omega⟩ ⟨j.val + 2 ^ k.val, h2⟩
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega))) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons, Circuit.matrix_append, ih,
        subregisterFredkinCircuit_matrix, subregisterSwapCircuit_matrix, controlledAncilla_mul]
  exact hmap (List.finRange (binaryShiftCount n k.val))

/-! ### Twofold one-hot `n²`-encoding (`main.tex:286-299, 595-596`) -/

/-- One-hot city encoding `Fin n ↪ (Fin n → Bool)` mapping city `u` to the indicator of `{u}`. -/
def oneHotCityEnc (n : ℕ) : Fin n ↪ (Fin n → Bool) where
  toFun u v := decide (v = u)
  inj' u₁ u₂ h := by
    have h1 := congrFun h u₁
    simpa using h1

@[simp] theorem oneHotCityEnc_apply (n : ℕ) (u v : Fin n) :
    oneHotCityEnc n u v = decide (v = u) := by
  rfl

/-- The feasible set for the twofold one-hot `n²`-encoding (`main.tex:296-299`). -/
abbrev oneHotFeasible (n : ℕ) (layout : Fin n × Fin n ≃ Fin (n * n)) : Set (Fin (n * n) → Bool) :=
  subregisterFeasible (oneHotCityEnc n) layout

/-- **Permutation-matrix characterization of the `n²`-encoding (`main.tex:296-299`):**
a bit string `x : Fin (n * n) → Bool` lies in `oneHotFeasible n layout` iff every city row `u`
and every time column `t` has exactly one `1`-bit. -/
theorem oneHotFeasible_iff_permMatrix (n : ℕ) (layout : Fin n × Fin n ≃ Fin (n * n))
    (x : Fin (n * n) → Bool) :
    x ∈ oneHotFeasible n layout ↔
      (∀ u : Fin n, (Finset.univ.filter fun t : Fin n => x (layout (t, u)) = true).card = 1) ∧
      (∀ t : Fin n, (Finset.univ.filter fun u : Fin n => x (layout (t, u)) = true).card = 1) := by
  constructor
  · rintro ⟨σ, rfl⟩
    constructor
    · intro u
      have hf : (Finset.univ.filter fun t : Fin n =>
          encodePerm (oneHotCityEnc n) layout σ (layout (t, u)) = true) = {σ.symm u} := by
        ext t
        simp [encodePerm_layout, eq_comm, Equiv.eq_symm_apply]
      rw [hf, Finset.card_singleton]
    · intro t
      have hf : (Finset.univ.filter fun u : Fin n =>
          encodePerm (oneHotCityEnc n) layout σ (layout (t, u)) = true) = {σ t} := by
        ext u
        simp [encodePerm_layout]
      rw [hf, Finset.card_singleton]
  · rintro ⟨hrow, hcol⟩
    have hex_col : ∀ t : Fin n, ∃! u : Fin n, x (layout (t, u)) = true := by
      intro t
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hcol t)
      refine ⟨u, ?_, ?_⟩
      · have hm : u ∈ Finset.univ.filter (fun v : Fin n => x (layout (t, v)) = true) := by
          rw [hu]; exact Finset.mem_singleton_self u
        exact (Finset.mem_filter.mp hm).2
      · intro v hv
        have hm : v ∈ ({u} : Finset (Fin n)) := by
          rw [← hu]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        exact Finset.mem_singleton.mp hm
    choose f hf_true hf_uniq using hex_col
    have hf_inj : Function.Injective f := by
      intro t₁ t₂ heq
      obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp (hrow (f t₁))
      have h1 : t₁ ∈ ({t₀} : Finset (Fin n)) := by
        rw [← ht₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ t₁, hf_true t₁⟩
      have h2 : t₂ ∈ ({t₀} : Finset (Fin n)) := by
        rw [← ht₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ t₂, heq ▸ hf_true t₂⟩
      rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨σ, ?_⟩
    funext q
    obtain ⟨⟨t, u⟩, rfl⟩ := layout.surjective q
    rw [encodePerm_layout]
    change decide (u = f t) = x (layout (t, u))
    cases hxu : x (layout (t, u))
    · simp only [decide_eq_false_iff_not]
      intro heq
      subst heq
      exact Bool.false_ne_true (hxu.symm.trans (hf_true t))
    · simp only [decide_eq_true_eq]
      exact hf_uniq t u hxu

/-- The identity permutation in the twofold one-hot `n²`-encoding has Hamming weight `n`, so
preparing it from `|0⟩` uses exactly `n` Pauli-X gates (`main.tex:595-596`). -/
theorem hammingWeight_oneHot_id (n : ℕ) (layout : Fin n × Fin n ≃ Fin (n * n)) :
    hammingWeight (encodePerm (oneHotCityEnc n) layout 1) = n := by
  rw [hammingWeight_eq_card_filter]
  trans (Finset.univ : Finset (Fin n)).card
  · refine Finset.card_bij (fun q _ => (layout.symm q).1) ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro q₁ hq₁ q₂ hq₂ hfst
      rw [Finset.mem_filter] at hq₁ hq₂
      have h1 : (layout.symm q₁).2 = (layout.symm q₁).1 := by
        simpa [encodePerm] using hq₁.2
      have h2 : (layout.symm q₂).2 = (layout.symm q₂).1 := by
        simpa [encodePerm] using hq₂.2
      apply layout.symm.injective
      exact Prod.ext hfst (by rw [h1, h2, hfst])
    · intro i _
      refine ⟨layout (i, i), ?_, by simp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [encodePerm_layout]⟩
  · exact Finset.card_fin n

/-! ### Compact `n ⌈log₂ n⌉`-encoding (`main.tex:301-310, 327-328, 597`) -/

/-- Binary city encoding `Fin n ↪ (Fin (Nat.clog 2 n) → Bool)` sending city `u` to the
`⌈log₂ n⌉`-bit binary representation of `u.val` (`main.tex:328, 597`). -/
def binaryCityEnc (n : ℕ) : Fin n ↪ (Fin (Nat.clog 2 n) → Bool) where
  toFun u k := Nat.testBit u.val k.val
  inj' u₁ u₂ h := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < Nat.clog 2 n
    · exact congrFun h ⟨k, hk⟩
    · have hpow : 2 ^ Nat.clog 2 n ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : u₁.val < 2 ^ k := lt_of_lt_of_le (lt_of_lt_of_le u₁.isLt
        (Nat.le_pow_clog one_lt_two n)) hpow
      have h2 : u₂.val < 2 ^ k := lt_of_lt_of_le (lt_of_lt_of_le u₂.isLt
        (Nat.le_pow_clog one_lt_two n)) hpow
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

@[simp] theorem binaryCityEnc_apply (n : ℕ) (u : Fin n) (k : Fin (Nat.clog 2 n)) :
    binaryCityEnc n u k = Nat.testBit u.val k.val := by
  rfl

/-- Decode an `r`-bit string (LSB-first) to a natural number. -/
def decodeBinary {r : ℕ} (b : Fin r → Bool) : ℕ :=
  ∑ k : Fin r, if b k then 2 ^ k.val else 0

/-- Decoding `binaryCityEnc n u` recovers `u.val` (`main.tex:328`). -/
theorem decodeBinary_binaryCityEnc (n : ℕ) (u : Fin n) :
    decodeBinary (binaryCityEnc n u) = u.val := by
  have hmod : ∀ (r : ℕ) (m : ℕ),
      (∑ k ∈ Finset.range r, if Nat.testBit m k then 2 ^ k else 0) = m % 2 ^ r := by
    intro r
    induction r with
    | zero => intro m; simp [Nat.mod_one]
    | succ r ih =>
      intro m
      rw [Finset.sum_range_succ, ih m, Nat.testBit_eq_decide_div_mod_eq]
      have h1 := Nat.div_add_mod (m / 2 ^ r) 2
      have h2 := Nat.div_add_mod m (2 ^ r)
      have h4 : m / 2 ^ (r + 1) = (m / 2 ^ r) / 2 := by
        rw [pow_succ, Nat.div_div_eq_div_mul]
      have hlt : 2 ^ r * (m / 2 ^ r % 2) + m % 2 ^ r < 2 ^ (r + 1) := by
        have hrem2 : m % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos r)
        rw [pow_succ]
        rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ r) with h0 | h1'
        · rw [h0]; omega
        · rw [h1']; omega
      have heq : m = 2 ^ (r + 1) * (m / 2 ^ (r + 1)) +
          (2 ^ r * (m / 2 ^ r % 2) + m % 2 ^ r) := by
        calc m = 2 ^ r * (m / 2 ^ r) + m % 2 ^ r := h2.symm
          _ = 2 ^ r * (2 * (m / 2 ^ r / 2) + m / 2 ^ r % 2) + m % 2 ^ r := by rw [h1]
          _ = 2 ^ (r + 1) * (m / 2 ^ (r + 1)) + (2 ^ r * (m / 2 ^ r % 2) + m % 2 ^ r) := by
              rw [h4, pow_succ]; ring
      have hdiv : m % 2 ^ (r + 1) = 2 ^ r * (m / 2 ^ r % 2) + m % 2 ^ r := by
        have hmod_eq := congrArg (· % 2 ^ (r + 1)) heq
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt] at hmod_eq
        exact hmod_eq
      rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ r) with h0 | h1'
      · simp [h0, hdiv]
      · simp [h1', hdiv, add_comm]
  unfold decodeBinary
  simp only [binaryCityEnc_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k => if Nat.testBit u.val k then 2 ^ k else 0), hmod]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le u.isLt (Nat.le_pow_clog one_lt_two n))

/-- `decodeBinary` is injective on `Fin r → Bool`. -/
theorem decodeBinary_injective (r : ℕ) : Function.Injective (@decodeBinary r) := by
  have hbit : ∀ (r : ℕ) (b : Fin r → Bool) (k : Fin r),
      Nat.testBit (decodeBinary b) k.val = b k := by
    intro r
    induction r with
    | zero => intro _ k; exact k.elim0
    | succ r ih =>
      intro b k
      have hsplit : decodeBinary b =
          decodeBinary (fun j : Fin r => b j.castSucc) +
            (if b (Fin.last r) then 2 ^ r else 0) := by
        unfold decodeBinary
        rw [Fin.sum_univ_castSucc]
        simp
      have hlt : decodeBinary (fun j : Fin r => b j.castSucc) < 2 ^ r := by
        have hbound : ∀ (m : ℕ) (c : Fin m → Bool), decodeBinary c < 2 ^ m := by
          intro m
          induction m with
          | zero => intro _; simp [decodeBinary]
          | succ m ihm =>
            intro c
            unfold decodeBinary
            rw [Fin.sum_univ_castSucc, pow_succ]
            have hprev := ihm (fun j : Fin m => c j.castSucc)
            unfold decodeBinary at hprev
            dsimp only at hprev
            cases c (Fin.last m) <;> simp <;> omega
        exact hbound r _
      rw [hsplit]
      refine Fin.lastCases ?_ (fun j => ?_) k
      · rw [Fin.val_last, Nat.testBit_eq_decide_div_mod_eq]
        cases hlast : b (Fin.last r)
        · simp [Nat.div_eq_of_lt hlt]
        · simp only [↓reduceIte, Nat.add_div_right _ (Nat.two_pow_pos r), Nat.div_eq_of_lt hlt]
          simp
      · rw [Fin.val_castSucc]
        have htest_add : ∀ (a : ℕ),
            Nat.testBit (a + if b (Fin.last r) then 2 ^ r else 0) j.val = Nat.testBit a j.val := by
          intro a
          cases b (Fin.last r)
          · simp
          · simp only [↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
            have hpow : 2 ^ r = 2 ^ j.val * (2 * 2 ^ (r - 1 - j.val)) := by
              rw [← pow_succ', ← pow_add]
              congr 1
              omega
            rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j.val),
              Nat.add_mul_mod_self_left]
        rw [htest_add, ih]
  intro b₁ b₂ heq
  funext k
  rw [← hbit r b₁ k, ← hbit r b₂ k, heq]

/-- The feasible set for the compact `n ⌈log₂ n⌉`-encoding (`main.tex:301-310, 328`). -/
abbrev binaryFeasible (n : ℕ) (layout : Fin n × Fin (Nat.clog 2 n) ≃ Fin (n * Nat.clog 2 n)) :
    Set (Fin (n * Nat.clog 2 n) → Bool) :=
  subregisterFeasible (binaryCityEnc n) layout

/-- **Characterization of feasible `n ⌈log₂ n⌉`-bit strings (`main.tex:306-308, 328`):**
a bit string belongs to `binaryFeasible n layout` iff its `n` decoded subregisters form a
permutation of `Fin n`. -/
theorem binaryFeasible_iff_perm (n : ℕ)
    (layout : Fin n × Fin (Nat.clog 2 n) ≃ Fin (n * Nat.clog 2 n))
    (x : Fin (n * Nat.clog 2 n) → Bool) :
    x ∈ binaryFeasible n layout ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ t : Fin n,
        decodeBinary (fun k => x (layout (t, k))) = (σ t).val := by
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨σ, fun t => ?_⟩
    simpa only [encodePerm_layout] using decodeBinary_binaryCityEnc n (σ t)
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    funext q
    obtain ⟨⟨t, k⟩, rfl⟩ := layout.surjective q
    rw [encodePerm_layout]
    have hsub : binaryCityEnc n (σ t) = fun j => x (layout (t, j)) := by
      apply decodeBinary_injective (Nat.clog 2 n)
      rw [decodeBinary_binaryCityEnc, hσ t]
    exact congrFun hsub k

/-! ### TSP instances and quadratic objective functions (`main.tex:281-292, 313-319`) -/

/-- An `n`-city Travelling Salesperson Problem instance on the complete weighted digraph `K_n`
with positive edge weights `w(u, v) > 0` for `u ≠ v` (`main.tex:281`). -/
@[ext] structure TspInstance (n : ℕ) where
  /-- Directed edge weights `w(u, v)`. -/
  weight : Fin n → Fin n → ℝ
  /-- Strict positivity of weights on edges without self-loops. -/
  weight_pos : ∀ u v : Fin n, u ≠ v → 0 < weight u v

/-- Total edge weight of the Hamiltonian cycle encoded by `σ ∈ S_n` (`main.tex:282-292`).
For `n ≤ 1`, a loopless complete digraph `K_n` has no edges, so the tour cost is `0`. -/
def tourCost {n : ℕ} (inst : TspInstance n) (σ : Equiv.Perm (Fin n)) : ℝ :=
  match n with
  | 0 => 0
  | 1 => 0
  | m + 2 =>
      inst.weight (σ (Fin.last (m + 1))) (σ 0) +
        ∑ t : Fin (m + 1), inst.weight (σ t.castSucc) (σ t.succ)

/-- Every Hamiltonian cycle in an `n`-city TSP instance (`n ≥ 2`) has strictly positive cost. -/
theorem tourCost_pos {n : ℕ} (hn : 2 ≤ n) (inst : TspInstance n) (σ : Equiv.Perm (Fin n)) :
    0 < tourCost inst σ := by
  match n with
  | 0 => omega
  | 1 => omega
  | m + 2 =>
    simp only [tourCost]
    have hne0 : σ (Fin.last (m + 1)) ≠ σ 0 := fun h => by
      have := congrArg Fin.val (σ.injective h)
      simp at this
    refine add_pos (inst.weight_pos _ _ hne0) ?_
    refine Finset.sum_pos (fun t _ => inst.weight_pos _ _ fun h => ?_) Finset.univ_nonempty
    have := congrArg Fin.val (σ.injective h)
    simp at this

/-- Quadratic objective function on the twofold one-hot `n²`-encoding (`main.tex:290`). -/
def oneHotObjective {n : ℕ} (inst : TspInstance n)
    (layout : Fin n × Fin n ≃ Fin (n * n)) (x : Fin (n * n) → Bool) : ℝ :=
  match n with
  | 0 => 0
  | 1 => 0
  | m + 2 =>
      ∑ u : Fin (m + 2), ∑ v : Fin (m + 2),
        inst.weight u v *
          ((if x (layout (Fin.last (m + 1), u)) && x (layout (0, v)) then (1 : ℝ) else 0) +
            ∑ t : Fin (m + 1),
              if x (layout (t.castSucc, u)) && x (layout (t.succ, v)) then 1 else 0)

/-- The quadratic objective `oneHotObjective` equals `tourCost` on every feasible bit string
(`main.tex:288-292`). -/
theorem oneHotObjective_encodePerm {n : ℕ} (inst : TspInstance n)
    (layout : Fin n × Fin n ≃ Fin (n * n)) (σ : Equiv.Perm (Fin n)) :
    oneHotObjective inst layout (encodePerm (oneHotCityEnc n) layout σ) = tourCost inst σ := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | m + 2 =>
    simp only [oneHotObjective, tourCost, encodePerm_layout, oneHotCityEnc_apply]
    have hterm : ∀ (a b : Fin (m + 2)),
        (∑ u : Fin (m + 2), ∑ v : Fin (m + 2),
          inst.weight u v * (if (decide (u = a) && decide (v = b)) = true then (1 : ℝ) else 0)) =
        inst.weight a b := by
      intro a b
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro v _ hvb; simp [hvb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro u _ hua
        refine Finset.sum_eq_zero fun v _ => ?_
        simp [hua]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · exact hterm (σ (Fin.last (m + 1))) (σ 0)
    · calc (∑ u : Fin (m + 2), ∑ v : Fin (m + 2), ∑ t : Fin (m + 1),
              inst.weight u v *
                (if (decide (u = σ t.castSucc) && decide (v = σ t.succ)) = true
                  then (1 : ℝ) else 0))
          = ∑ u : Fin (m + 2), ∑ t : Fin (m + 1), ∑ v : Fin (m + 2),
              inst.weight u v *
                (if (decide (u = σ t.castSucc) && decide (v = σ t.succ)) = true
                  then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ t : Fin (m + 1), ∑ u : Fin (m + 2), ∑ v : Fin (m + 2),
              inst.weight u v *
                (if (decide (u = σ t.castSucc) && decide (v = σ t.succ)) = true
                  then (1 : ℝ) else 0) := Finset.sum_comm
        _ = ∑ t : Fin (m + 1), inst.weight (σ t.castSucc) (σ t.succ) :=
            Finset.sum_congr rfl fun t _ => hterm (σ t.castSucc) (σ t.succ)

/-- Reduced quadratic objective on `(n - 1)²`-bit strings obtained by fixing the last city
`Fin.last (n - 1)` as starting/ending city (`main.tex:313-318`). -/
def reducedOneHotObjective {m : ℕ} (inst : TspInstance (m + 1))
    (layout : Fin m × Fin m ≃ Fin (m * m)) (x : Fin (m * m) → Bool) : ℝ :=
  match m with
  | 0 => 0
  | k + 1 =>
      ∑ u : Fin (k + 1),
        (inst.weight (Fin.last (k + 1)) u.castSucc *
            (if x (layout (0, u)) then (1 : ℝ) else 0) +
          inst.weight u.castSucc (Fin.last (k + 1)) *
            (if x (layout (Fin.last k, u)) then (1 : ℝ) else 0) +
          ∑ v : Fin (k + 1), ∑ t : Fin k,
            inst.weight u.castSucc v.castSucc *
              (if x (layout (t.castSucc, u)) && x (layout (t.succ, v)) then 1 else 0))

/-- Fixing the last city removes the `n`-fold degeneracy: `reducedOneHotObjective` on an encoded
permutation `σ ∈ S_{n - 1}` equals `tourCost` of the embedded permutation `embedPermCastSucc σ`
in `S_n` (`main.tex:311-319`). -/
theorem reducedOneHotObjective_encodePerm {m : ℕ} (inst : TspInstance (m + 1))
    (layout : Fin m × Fin m ≃ Fin (m * m)) (σ : Equiv.Perm (Fin m)) :
    reducedOneHotObjective inst layout (encodePerm (oneHotCityEnc m) layout σ) =
      tourCost inst (embedPermCastSucc σ) := by
  match m with
  | 0 => rfl
  | k + 1 =>
    simp only [reducedOneHotObjective, tourCost, encodePerm_layout, oneHotCityEnc_apply]
    have hsingle : ∀ (f : Fin (k + 1) → ℝ) (a : Fin (k + 1)),
        (∑ u : Fin (k + 1), f u * (if decide (u = a) = true then (1 : ℝ) else 0)) = f a := by
      intro f a
      rw [Finset.sum_eq_single a]
      · simp
      · intro u _ hua; simp [hua]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hpair : ∀ (a b : Fin (k + 1)),
        (∑ u : Fin (k + 1), ∑ v : Fin (k + 1),
          inst.weight u.castSucc v.castSucc *
            (if (decide (u = a) && decide (v = b)) = true then (1 : ℝ) else 0)) =
        inst.weight a.castSucc b.castSucc := by
      intro a b
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro v _ hvb; simp [hvb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro u _ hua
        refine Finset.sum_eq_zero fun v _ => ?_
        simp [hua]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [Finset.sum_add_distrib]
    rw [hsingle (fun u => inst.weight (Fin.last (k + 1)) u.castSucc) (σ 0),
      hsingle (fun u => inst.weight u.castSucc (Fin.last (k + 1))) (σ (Fin.last k))]
    have hmid :
        (∑ u : Fin (k + 1), ∑ v : Fin (k + 1), ∑ t : Fin k,
          inst.weight u.castSucc v.castSucc *
            (if (decide (u = σ t.castSucc) && decide (v = σ t.succ)) = true then (1 : ℝ) else 0)) =
        ∑ t : Fin k, inst.weight (σ t.castSucc).castSucc (σ t.succ).castSucc := by
      calc (∑ u : Fin (k + 1), ∑ v : Fin (k + 1), ∑ t : Fin k,
              inst.weight u.castSucc v.castSucc *
                (if (decide (u = σ t.castSucc) && decide (v = σ t.succ)) = true
                  then (1 : ℝ) else 0))
          = ∑ u : Fin (k + 1), ∑ t : Fin k, ∑ v : Fin (k + 1),
              inst.weight u.castSucc v.castSucc *
                (if (decide (u = σ t.castSucc) && decide (v = σ t.succ)) = true
                  then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ t : Fin k, ∑ u : Fin (k + 1), ∑ v : Fin (k + 1),
              inst.weight u.castSucc v.castSucc *
                (if (decide (u = σ t.castSucc) && decide (v = σ t.succ)) = true
                  then (1 : ℝ) else 0) := Finset.sum_comm
        _ = ∑ t : Fin k, inst.weight (σ t.castSucc).castSucc (σ t.succ).castSucc :=
            Finset.sum_congr rfl fun t _ => hpair (σ t.castSucc) (σ t.succ)
    rw [hmid, Fin.sum_univ_castSucc, embedPermCastSucc_apply_last,
      show (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc from rfl,
      embedPermCastSucc_apply_castSucc,
      show (Fin.last k).succ = Fin.last (k + 1) from rfl,
      embedPermCastSucc_apply_castSucc, embedPermCastSucc_apply_last]
    have hsum_eq :
        (∑ i : Fin k,
          inst.weight (embedPermCastSucc σ i.castSucc.castSucc)
            (embedPermCastSucc σ i.castSucc.succ)) =
        ∑ t : Fin k, inst.weight (σ t.castSucc).castSucc (σ t.succ).castSucc := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [embedPermCastSucc_apply_castSucc,
        show t.castSucc.succ = t.succ.castSucc from rfl,
        embedPermCastSucc_apply_castSucc]
    rw [hsum_eq]
    ring

end Papers.arxiv_2604_24297
