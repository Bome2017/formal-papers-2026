module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Gu, David Pym, Eike Ritter, Edmund
   Robinson, "Continuations and Completeness in Proof-theoretic Semantics", arXiv:2605.04689,
   https://arxiv.org/abs/2605.04689. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Intuitionistic.Lindenbaum
public import PaperLib.Order.Frame.Nucleus

import PaperLib.Order.Frame.Subframe

/-!
# Nuclei, Sublocales, and Twisted Interpretations in Complete Heyting Algebras

This module formalizes Section 7 (`sec:Nuclei`) of `main.tex`
(`arXiv:2605.04689`) inside `namespace Papers.«arxiv-2605.04689»` on Mathlib's `Order.Frame`,
`Nucleus`, and `Sublocale` APIs and `PaperLib.Order.Frame.Nucleus`:
Galois-connection over-approximations for order quotients, the complete Heyting algebra structure
on fixpoint sublocales `H_j = Set.range j`, preservation of Heyting exponentials into `H_j`,
canonical codense nuclei `a ↦ (a ⇨ h) ⇨ h` and infima of families of nuclei, and the `j`-twisted
formula interpretation `nucleusEval j σ φ` alongside its equality with standard evaluation inside
`H_j`.

## Main declarations

- `galoisInsertion_comp_eq_sSup`: best over-approximation identity
  `i (p h) = sSup {h' | p h' ≤ p h}` for a Galois insertion `p ⊣ i`.
- `nucleus_apply_eq_self_of_mem_range`, `nucleus_top_mem_range`, `nucleus_inf_mem_range`,
  `nucleus_sSup_range_eq`, `nucleus_himp_mem_range_of_mem_range`, `nucleus_coe_himp_range`:
  fixpoint characterization, lattice, and Heyting exponential properties of `Set.range j`
  for `j : Nucleus H`.
- `codenseNucleus_apply`, `iInf_nuclei_apply`: codense nuclei $\lambda a.\, (a \to h) \to h$ and
  pointwise infima of arbitrary families of nuclei.
- `nucleusEval`, `nucleusEval_mem_range`, `nucleusEval_eq_coe_eval_range`: non-standard
  `j`-twisted interpretation of `IntFormula At` in `H` and identification with canonical
  `IntFormula.eval` in the complete Heyting algebra `Set.range j`.

## Source correspondence

- `main.tex` (`\label{sec:Nuclei}`):
  - Best over-approximation via Galois connection: `galoisInsertion_comp_eq_sSup`.
  - `\label{def:nucleus}`: Mathlib's `Nucleus`, `Nucleus.mem_range`,
    `nucleus_apply_eq_self_of_mem_range`.
  - Fixpoint Heyting algebra $H_j$: Mathlib's `Nucleus.instFrameElemRange`,
    `nucleus_top_mem_range`, `nucleus_inf_mem_range`, `nucleus_sSup_range_eq`,
    `nucleus_sSup_range_inf_eq`.
  - Exponential closure into $H_j$: `nucleus_himp_mem_range_of_mem_range`,
    `nucleus_coe_himp_range`.
  - Codense nucleus $\lambda a.\, (a \to h) \to h$: `codenseNucleus_apply` (via
    `Nucleus.codenseNucleus` from `PaperLib.Order.Frame.Nucleus`).
  - Infimum of nuclei $\bigwedge_\alpha j_\alpha$: `iInf_nuclei_apply` (via
    `Nucleus.iInf_apply`).
  - Non-standard $j$-interpretation $\db{\phi}_j$: `nucleusEval`, `nucleusEval_var`,
    `nucleusEval_top`, `nucleusEval_and`, `nucleusEval_imp`, `nucleusEval_bot`, `nucleusEval_or`,
    `nucleusEval_eq_coe_eval_range`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2605_04689

section GaloisQuotient

variable {H K : Type*} [CompleteLattice H] [CompleteLattice K]

/-- If `p : H →o K` and `i : K →o H` form a `GaloisInsertion p i` (best over-approximation
quotient), then `(i ∘ p) h = ⨆ {h' | p h' ≤ p h}`. -/
theorem galoisInsertion_comp_eq_sSup {p : H →o K} {i : K →o H} (gi : GaloisInsertion p i)
    (h : H) : i (p h) = sSup {h' : H | p h' ≤ p h} :=
  le_antisymm (le_sSup (show i (p h) ∈ {h' : H | p h' ≤ p h} from gi.gc.l_u_le (p h)))
    (sSup_le fun _ hh' ↦ gi.gc.le_u hh')

end GaloisQuotient

section CompleteHeyting

variable {H : Type*} [Order.Frame H]

/-- Every element of `Set.range j` is fixed by `j`. -/
theorem nucleus_apply_eq_self_of_mem_range {j : Nucleus H} {x : H} (hx : x ∈ Set.range j) :
    j x = x :=
  Nucleus.mem_range.mp hx

/-- The top element `⊤ : H` belongs to the fixpoint algebra `Set.range j`. -/
theorem nucleus_top_mem_range (j : Nucleus H) : (⊤ : H) ∈ Set.range j :=
  Nucleus.mem_range.mpr (map_top j)

/-- The fixpoint algebra `Set.range j` is closed under binary meets `⊓`. -/
theorem nucleus_inf_mem_range {j : Nucleus H} {a b : H}
    (ha : a ∈ Set.range j) (hb : b ∈ Set.range j) : a ⊓ b ∈ Set.range j :=
  Nucleus.mem_range.mpr <| by
    rw [j.map_inf, Nucleus.mem_range.mp ha, Nucleus.mem_range.mp hb]

/-- Characterization of upper bounds of `j (sSup s)` by fixpoints `b ∈ Set.range j`. -/
theorem nucleus_apply_sSup_le_iff {j : Nucleus H} {s : Set H} {b : H}
    (hb : b ∈ Set.range j) :
    j (sSup s) ≤ b ↔ ∀ a ∈ s, a ≤ b := by
  refine ⟨fun h a ha ↦ (le_sSup ha).trans (j.le_apply.trans h), fun h ↦ ?_⟩
  calc j (sSup s) ≤ j b := j.monotone (sSup_le h)
    _ = b := Nucleus.mem_range.mp hb

/-- In the complete Heyting algebra `Set.range j`, the supremum of `S : Set (Set.range j)`
has underlying element `j (sSup (Subtype.val '' S))`. -/
theorem nucleus_sSup_range_eq (j : Nucleus H) (S : Set (Set.range j)) :
    ((sSup S : Set.range j) : H) = j (sSup (Subtype.val '' S)) := by
  refine le_antisymm ?_ ?_
  · have hmem : j (sSup (Subtype.val '' S)) ∈ Set.range j := ⟨_, rfl⟩
    change ((sSup S : Set.range j) : H) ≤ (⟨j (sSup (Subtype.val '' S)), hmem⟩ : Set.range j).1
    refine Subtype.coe_le_coe.mpr (sSup_le fun a ha ↦ Subtype.coe_le_coe.mpr ?_)
    exact (le_sSup (Set.mem_image_of_mem Subtype.val ha)).trans j.le_apply
  · rw [nucleus_apply_sSup_le_iff (sSup S).2]
    rintro _ ⟨a, ha, rfl⟩
    exact Subtype.coe_le_coe.mpr (le_sSup ha)

/-- Infinite distributivity inside `Set.range j`:
`j (sSup (Subtype.val '' S)) ⊓ b = j (sSup ((fun a : Set.range j ↦ a.1 ⊓ b) '' S))`
for `b ∈ Set.range j`. -/
theorem nucleus_sSup_range_inf_eq (j : Nucleus H) (S : Set (Set.range j)) {b : H}
    (hb : b ∈ Set.range j) :
    j (sSup (Subtype.val '' S)) ⊓ b = j (sSup ((fun a : Set.range j ↦ a.1 ⊓ b) '' S)) := by
  calc j (sSup (Subtype.val '' S)) ⊓ b
    _ = j (sSup (Subtype.val '' S)) ⊓ j b := by rw [Nucleus.mem_range.mp hb]
    _ = j (sSup (Subtype.val '' S) ⊓ b) := j.map_inf.symm
    _ = j (⨆ x ∈ Subtype.val '' S, x ⊓ b) := by rw [sSup_inf_eq]
    _ = j (sSup ((fun a : Set.range j ↦ a.1 ⊓ b) '' S)) := by
      congr 1
      rw [sSup_image]
      refine le_antisymm (iSup₂_le ?_) (iSup₂_le ?_)
      · rintro _ ⟨a, ha, rfl⟩
        exact le_iSup₂ (f := fun (x : Set.range j) (_ : x ∈ S) ↦ x.1 ⊓ b) a ha
      · intro a ha
        exact le_iSup₂ (f := fun (x : H) (_ : x ∈ Subtype.val '' S) ↦ x ⊓ b)
          a.1 (Set.mem_image_of_mem Subtype.val ha)

/-- If `b ∈ Set.range j`, then `a ⇨ b ∈ Set.range j` for every `a : H`. -/
theorem nucleus_himp_mem_range_of_mem_range {j : Nucleus H} (a : H) {b : H}
    (hb : b ∈ Set.range j) : a ⇨ b ∈ Set.range j := by
  rcases hb with ⟨b₀, rfl⟩
  exact Nucleus.mem_range.mpr (j.map_himp_apply a b₀)

/-- The Heyting implication in `Set.range j` coincides with the ambient Heyting implication
in `H`. -/
theorem nucleus_coe_himp_range {j : Nucleus H} (a b : Set.range j) :
    ((a ⇨ b : Set.range j) : H) = (a : H) ⇨ (b : H) := by
  have hmem : (a : H) ⇨ (b : H) ∈ Set.range j :=
    nucleus_himp_mem_range_of_mem_range a.1 b.2
  refine le_antisymm ?_ ?_
  · rw [le_himp_iff]
    have hle : (a ⇨ b) ⊓ a ≤ b := himp_inf_le
    exact Subtype.coe_le_coe.mpr hle
  · change (⟨(a : H) ⇨ (b : H), hmem⟩ : Set.range j) ≤ a ⇨ b
    rw [le_himp_iff]
    change ((a : H) ⇨ (b : H)) ⊓ (a : H) ≤ (b : H)
    exact himp_inf_le

/-- The top element in `Set.range j` has underlying element `⊤ : H`. -/
theorem nucleus_coe_top_range (j : Nucleus H) : ((⊤ : Set.range j) : H) = ⊤ :=
  le_antisymm le_top (by
    change (⟨⊤, nucleus_top_mem_range j⟩ : Set.range j).1 ≤ (⊤ : Set.range j).1
    exact Subtype.coe_le_coe.mpr le_top)

/-- Binary meet in `Set.range j` has underlying element `a ⊓ b` in `H`. -/
theorem nucleus_coe_inf_range {j : Nucleus H} (a b : Set.range j) :
    ((a ⊓ b : Set.range j) : H) = (a : H) ⊓ (b : H) :=
  le_antisymm (le_inf (Subtype.coe_le_coe.mpr inf_le_left) (Subtype.coe_le_coe.mpr inf_le_right))
    (by
      have hmem : (a : H) ⊓ (b : H) ∈ Set.range j := nucleus_inf_mem_range a.2 b.2
      change (⟨(a : H) ⊓ (b : H), hmem⟩ : Set.range j).1 ≤ (a ⊓ b : Set.range j).1
      exact Subtype.coe_le_coe.mpr (le_inf (Subtype.coe_le_coe.mpr inf_le_left)
        (Subtype.coe_le_coe.mpr inf_le_right)))

/-- The bottom element in `Set.range j` has underlying element `j ⊥`. -/
theorem nucleus_coe_bot_range (j : Nucleus H) : ((⊥ : Set.range j) : H) = j ⊥ :=
  le_antisymm
    (by
      have hmem : j ⊥ ∈ Set.range j := ⟨⊥, rfl⟩
      exact Subtype.coe_le_coe.mpr (bot_le : (⊥ : Set.range j) ≤ ⟨j ⊥, hmem⟩))
    ((j.monotone bot_le).trans (Nucleus.mem_range.mp (⊥ : Set.range j).2).le)

/-- Binary join in `Set.range j` has underlying element `j (a ⊔ b)`. -/
theorem nucleus_coe_sup_range {j : Nucleus H} (a b : Set.range j) :
    ((a ⊔ b : Set.range j) : H) = j ((a : H) ⊔ (b : H)) :=
  le_antisymm
    (by
      have hmem : j ((a : H) ⊔ (b : H)) ∈ Set.range j := ⟨_, rfl⟩
      have hle : a ⊔ b ≤ (⟨j ((a : H) ⊔ (b : H)), hmem⟩ : Set.range j) :=
        sup_le
          (Subtype.coe_le_coe.mpr (show (a : H) ≤ j ((a : H) ⊔ (b : H)) from
            le_sup_left.trans j.le_apply))
          (Subtype.coe_le_coe.mpr (show (b : H) ≤ j ((a : H) ⊔ (b : H)) from
            le_sup_right.trans j.le_apply))
      exact Subtype.coe_le_coe.mpr hle)
    (by
      have hmem : (a ⊔ b : Set.range j).1 ∈ Set.range j := (a ⊔ b).2
      calc j ((a : H) ⊔ (b : H))
        _ ≤ j (a ⊔ b : Set.range j).1 :=
          j.monotone (sup_le (Subtype.coe_le_coe.mpr le_sup_left)
            (Subtype.coe_le_coe.mpr le_sup_right))
        _ = (a ⊔ b : Set.range j).1 := Nucleus.mem_range.mp hmem)

/-- Pointwise formula for the codense nucleus $a \mapsto (a \to h) \to h$ on a complete Heyting
algebra `H` (Lemma 1097 of Section 7). -/
theorem codenseNucleus_apply (h a : H) : Nucleus.codenseNucleus h a = (a ⇨ h) ⇨ h :=
  Nucleus.codenseNucleus_apply h a

/-- Pointwise formula for the infimum $\bigwedge_{\alpha \in A} j_\alpha$ of an arbitrary family
of nuclei on `H` (Lemma 1107 of Section 7). -/
theorem iInf_nuclei_apply {A : Type*} (j : A → Nucleus H) (a : H) :
    (⨅ α : A, j α) a = ⨅ α : A, j α a :=
  Nucleus.iInf_apply j a

end CompleteHeyting

/-! ### Twisted $j$-Interpretation of `IntFormula` in a Frame -/

section NucleusInterpretation

variable {At : Type u} {H : Type*} [Order.Frame H]

/-- Non-standard interpretation `nucleusEval j σ φ` ($\db{\varphi}_j$) in `H`
induced by a nucleus `j : Nucleus H` and an atomic valuation `σ : At → H`. -/
def nucleusEval (j : Nucleus H) (σ : At → H) : IntFormula At → H
  | .var a => j (σ a)
  | .bot => j ⊥
  | .and φ ψ => nucleusEval j σ φ ⊓ nucleusEval j σ ψ
  | .or φ ψ => j (nucleusEval j σ φ ⊔ nucleusEval j σ ψ)
  | .imp φ ψ => nucleusEval j σ φ ⇨ nucleusEval j σ ψ

/-- Definitional unfolding of `nucleusEval`. -/
lemma nucleusEval_def (j : Nucleus H) (σ : At → H) (φ : IntFormula At) :
    nucleusEval j σ φ = match φ with
      | .var a => j (σ a)
      | .bot => j ⊥
      | .and φ ψ => nucleusEval j σ φ ⊓ nucleusEval j σ ψ
      | .or φ ψ => j (nucleusEval j σ φ ⊔ nucleusEval j σ ψ)
      | .imp φ ψ => nucleusEval j σ φ ⇨ nucleusEval j σ ψ := by
  cases φ <;> rfl

/-- Atomic clause of `nucleusEval`: $\db{a}_j = j(\sigma a)$. -/
@[simp, grind =] lemma nucleusEval_var (j : Nucleus H) (σ : At → H) (a : At) :
    nucleusEval j σ (.var a) = j (σ a) := rfl

/-- Falsum clause of `nucleusEval`: $\db{\bot}_j = j(\bot)$. -/
@[simp, grind =] lemma nucleusEval_bot (j : Nucleus H) (σ : At → H) :
    nucleusEval j σ (.bot : IntFormula At) = j ⊥ := rfl

/-- Conjunction clause of `nucleusEval`:
$\db{\varphi \wedge \psi}_j = \db{\varphi}_j \sqcap \db{\psi}_j$. -/
@[simp, grind =] lemma nucleusEval_and (j : Nucleus H) (σ : At → H) (φ ψ : IntFormula At) :
    nucleusEval j σ (φ.and ψ) = nucleusEval j σ φ ⊓ nucleusEval j σ ψ := rfl

/-- Disjunction clause of `nucleusEval`:
$\db{\varphi \vee \psi}_j = j(\db{\varphi}_j \sqcup \db{\psi}_j)$. -/
@[simp, grind =] lemma nucleusEval_or (j : Nucleus H) (σ : At → H) (φ ψ : IntFormula At) :
    nucleusEval j σ (φ.or ψ) = j (nucleusEval j σ φ ⊔ nucleusEval j σ ψ) := rfl

/-- Implication clause of `nucleusEval`:
$\db{\varphi \supset \psi}_j = \db{\varphi}_j \Rightarrow \db{\psi}_j$. -/
@[simp, grind =] lemma nucleusEval_imp (j : Nucleus H) (σ : At → H) (φ ψ : IntFormula At) :
    nucleusEval j σ (φ.imp ψ) = nucleusEval j σ φ ⇨ nucleusEval j σ ψ := rfl

/-- Verum clause of `nucleusEval`: $\db{\top}_j = \top = j(\top)$. -/
@[simp, grind =] theorem nucleusEval_top (j : Nucleus H) (σ : At → H) :
    nucleusEval j σ (.top : IntFormula At) = ⊤ := by
  simp [IntFormula.top_def]

/-- Every value `nucleusEval j σ φ` lies in the fixpoint sublocale `Set.range j`. -/
theorem nucleusEval_mem_range (j : Nucleus H) (σ : At → H) (φ : IntFormula At) :
    nucleusEval j σ φ ∈ Set.range j := by
  induction φ with
  | var a => exact ⟨σ a, rfl⟩
  | bot => exact ⟨⊥, rfl⟩
  | and _ _ ih₁ ih₂ => exact nucleus_inf_mem_range ih₁ ih₂
  | or _ _ => exact ⟨_, rfl⟩
  | imp _ _ _ ih₂ => exact nucleus_himp_mem_range_of_mem_range _ ih₂

/-- Fixpoint equation $j(\db{\varphi}_j) = \db{\varphi}_j$. -/
@[simp] theorem apply_nucleusEval (j : Nucleus H) (σ : At → H) (φ : IntFormula At) :
    j (nucleusEval j σ φ) = nucleusEval j σ φ :=
  Nucleus.mem_range.mp (nucleusEval_mem_range j σ φ)

/-- The `j`-twisted conjunction equation
$j(\db{\varphi}_j \sqcap \db{\psi}_j) = \db{\varphi}_j \sqcap \db{\psi}_j$. -/
theorem apply_nucleusEval_and (j : Nucleus H) (σ : At → H) (φ ψ : IntFormula At) :
    j (nucleusEval j σ φ ⊓ nucleusEval j σ ψ) = nucleusEval j σ (φ.and ψ) :=
  apply_nucleusEval j σ (φ.and ψ)

/-- The `j`-twisted implication equation
$j(\db{\varphi}_j \Rightarrow \db{\psi}_j) = \db{\varphi}_j \Rightarrow \db{\psi}_j$. -/
theorem apply_nucleusEval_imp (j : Nucleus H) (σ : At → H) (φ ψ : IntFormula At) :
    j (nucleusEval j σ φ ⇨ nucleusEval j σ ψ) = nucleusEval j σ (φ.imp ψ) :=
  apply_nucleusEval j σ (φ.imp ψ)

/-- The `j`-twisted interpretation `nucleusEval j σ φ` in `H` coincides with standard Heyting
evaluation `IntFormula.eval` in the complete Heyting algebra `Set.range j` under
`a ↦ j.restrict (σ a)`. -/
theorem nucleusEval_eq_coe_eval_range (j : Nucleus H) (σ : At → H) (φ : IntFormula At) :
    nucleusEval j σ φ = ((φ.eval (fun a ↦ j.restrict (σ a)) : Set.range j) : H) := by
  induction φ with
  | var a => rfl
  | bot => simp [nucleus_coe_bot_range]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂, nucleus_coe_inf_range]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂, nucleus_coe_sup_range]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂, nucleus_coe_himp_range]

end NucleusInterpretation

section Witnesses

/-- Non-vacuity and separation witness on `Fin 3` with `j = Nucleus.codenseNucleus 1`:
`nucleusEval j σ .bot = 1 ≠ ⊥`, separating `nucleusEval` from standard `eval`. -/
theorem nucleusEval_bot_fin_three_ne_bot :
    nucleusEval (Nucleus.codenseNucleus (1 : Fin 3))
      (fun (_ : Unit) ↦ (0 : Fin 3)) IntFormula.bot ≠ (⊥ : Fin 3) := by
  rw [nucleusEval_bot, Nucleus.codenseNucleus_apply]
  change (((0 : Fin 3) ⇨ (1 : Fin 3)) ⇨ (1 : Fin 3)) ≠ 0
  decide

end Witnesses

end Papers.arxiv_2605_04689
