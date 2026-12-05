module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juha Kontinen, Ivano Ciardelli, "On the
   Expressive Power of Inquisitive Team Logic and Inquisitive First-Order Logic",
   arXiv:2603.08646, https://arxiv.org/abs/2603.08646, DOI:
   https://doi.org/10.4204/EPTCS.447.31. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08646.ComplexityInqBT.InCoNP
public import PaperLib.Computability.Complexity.ThreeSAT

import PaperLib.Computability.Complexity.CookLevin.Equisatisfiability
import PaperLib.Computability.Complexity.CookLevin.MicroMachine
import PaperLib.Computability.Complexity.CookLevin.PolyTime
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.CookLevin.Tableau
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# $\mathrm{coNP}$-Completeness of `InqBT` Model Checking over Finite Structures

This module formalizes the reduction and $\mathrm{coNP}$-completeness proof for Section 3 (second
part, Theorem 3) of Kontinen and Ciardelli (`arXiv:2603.08646`), re-exporting
`Papers.arxiv_2603_08646.ComplexityInqBT.InCoNP`:

1. **Carrier, Formula, and $\mathrm{coNP}$ Membership** (via `ComplexityInqBT.InCoNP`):
   `VCRel`, `vcLang`, `CoNPVar`, `phiCoNP`, `FiniteVCTeam`, `inqBTCoNPLang`,
   `encodeFiniteVCTeam`, and `theorem3_inCoNP`.
2. **Reduction from `threeSATLanguageᶜ` (`redThreeSATToVC`)**: Three-row-per-clause encoding of a
   `ThreeSATInstance` as a `FiniteVCTeam` (mapping empty CNFs to `rawRedThreeSATToVC
   satWitnessThreeSAT`), proved faithful in `redThreeSATToVC_spec` and polynomial-time computable in
   `computableInPolyTime_redThreeSATToVC`.
3. **$\mathrm{coNP}$-Hardness and Non-Triviality (`theorem3_coNPHard`, `theorem3_non_trivial`)**:
   Every language in `InCoNP e` polynomial-time many-one reduces to `inqBTCoNPLang` via Cook–Levin
   and `threeSATLanguageᶜ`, proved under standard Lean axioms.

## Main declarations

- `rawRedThreeSATToVC`, `redThreeSATToVC`, `redThreeSATToVC_def`, `redThreeSATToVC_spec`.
- `computableInPolyTime_redThreeSATToVC`, `polyTimeManyOneReducible_compl_threeSAT_inqBTCoNP`.
- `theorem3_coNPHard`, `theorem3_non_trivial` (together with `theorem3_inCoNP` re-exported from
  `ComplexityInqBT.InCoNP`).

## Source correspondence

Corresponds to `Kontinen_Ciardelli.tex`, Section 3 (lines 348–400):
- Theorem 3 statement (lines 348–352): `theorem3_inCoNP`, `theorem3_coNPHard`,
  `theorem3_non_trivial`.
- Three-row-per-clause encoding table and structure `M_θ` (lines 363–378): `vcLang`,
  `FiniteVCTeam`, `rawRedThreeSATToVC`, `redThreeSATToVC`.
- Soundness/completeness of the reduction (lines 380–398): `phiCoNP`, `redThreeSATToVC_spec`.
- Membership in `coNP` (line 399): `vcWitnessCheck`, `theorem3_inCoNP` (in
  `ComplexityInqBT.InCoNP`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_08646

section LocalPolyCombinators
open Computability
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
end LocalPolyCombinators

/-! ### 1. Reduction from `threeSATLanguageᶜ` (`redThreeSATToVC`) -/

private lemma cond_one_zero_lt_two (b : Bool) : cond b 1 0 < 2 := by cases b <;> decide

/-- Raw three-row-per-clause encoding of a `ThreeSATInstance` as a `FiniteVCTeam`.
Indices `0..3` represent parity `{0, 1}` and positions `{1, 2, 3}`, `4..4 + numVars - 1` represent
variables (marked by `V`), and `4 + numVars..4 + numVars + clauses.length - 1` represent clauses
(marked by `C`). -/
def rawRedThreeSATToVC (Φ : Computability.ThreeSATInstance) : FiniteVCTeam where
  sizePred := 3 + Φ.numVars + Φ.clauses.length
  VPred d := decide (4 ≤ d.1 ∧ d.1 < 4 + Φ.numVars)
  CPred d := decide (4 + Φ.numVars ≤ d.1)
  rows := (List.finRange Φ.clauses.length).flatMap fun i ↦
    let c := Φ.clauses[i.1]'i.2
    let zVal : Fin (3 + Φ.numVars + Φ.clauses.length + 1) := ⟨4 + Φ.numVars + i.1, by omega⟩
    [ (zVal, ⟨1, by omega⟩, ⟨4 + c.1.1.1, by omega⟩,
        ⟨cond c.1.2 1 0, by have := cond_one_zero_lt_two c.1.2; omega⟩),
      (zVal, ⟨2, by omega⟩, ⟨4 + c.2.1.1.1, by omega⟩,
        ⟨cond c.2.1.2 1 0, by have := cond_one_zero_lt_two c.2.1.2; omega⟩),
      (zVal, ⟨3, by omega⟩, ⟨4 + c.2.2.1.1, by omega⟩,
        ⟨cond c.2.2.2 1 0, by have := cond_one_zero_lt_two c.2.2.2; omega⟩) ]

private lemma cond_one_zero_lt_sizePred (Φ : Computability.ThreeSATInstance) (b : Bool) :
    cond b 1 0 < (rawRedThreeSATToVC Φ).sizePred + 1 := by
  have := cond_one_zero_lt_two b
  dsimp only [rawRedThreeSATToVC]
  omega

private lemma mem_rows_rawRedThreeSATToVC {Φ : Computability.ThreeSATInstance}
    {r : Fin (3 + Φ.numVars + Φ.clauses.length + 1) ×
      Fin (3 + Φ.numVars + Φ.clauses.length + 1) ×
      Fin (3 + Φ.numVars + Φ.clauses.length + 1) ×
      Fin (3 + Φ.numVars + Φ.clauses.length + 1)}
    (hr : r ∈ (rawRedThreeSATToVC Φ).rows) :
    ∃ j : Fin Φ.clauses.length,
      let c := Φ.clauses[j.1]'j.2
      let zVal : Fin (3 + Φ.numVars + Φ.clauses.length + 1) := ⟨4 + Φ.numVars + j.1, by omega⟩
      r = (zVal, ⟨1, by omega⟩, ⟨4 + c.1.1.1, by omega⟩,
            ⟨cond c.1.2 1 0, by have := cond_one_zero_lt_two c.1.2; omega⟩) ∨
      r = (zVal, ⟨2, by omega⟩, ⟨4 + c.2.1.1.1, by omega⟩,
            ⟨cond c.2.1.2 1 0, by have := cond_one_zero_lt_two c.2.1.2; omega⟩) ∨
      r = (zVal, ⟨3, by omega⟩, ⟨4 + c.2.2.1.1, by omega⟩,
            ⟨cond c.2.2.2 1 0, by have := cond_one_zero_lt_two c.2.2.2; omega⟩) := by
  have hr' : r ∈ (List.finRange Φ.clauses.length).flatMap fun i ↦
      let c := Φ.clauses[i.1]'i.2
      let zVal : Fin (3 + Φ.numVars + Φ.clauses.length + 1) := ⟨4 + Φ.numVars + i.1, by omega⟩
      [ (zVal, ⟨1, by omega⟩, ⟨4 + c.1.1.1, by omega⟩,
          ⟨cond c.1.2 1 0, by have := cond_one_zero_lt_two c.1.2; omega⟩),
        (zVal, ⟨2, by omega⟩, ⟨4 + c.2.1.1.1, by omega⟩,
          ⟨cond c.2.1.2 1 0, by have := cond_one_zero_lt_two c.2.1.2; omega⟩),
        (zVal, ⟨3, by omega⟩, ⟨4 + c.2.2.1.1, by omega⟩,
          ⟨cond c.2.2.2 1 0, by have := cond_one_zero_lt_two c.2.2.2; omega⟩) ] := hr
  rcases List.mem_flatMap.mp hr' with ⟨j, _, hrj⟩
  refine ⟨j, ?_⟩
  rw [List.mem_cons, List.mem_cons, List.mem_cons, List.mem_nil_iff, or_false] at hrj
  exact hrj

/-- Canonical polynomial-time reduction `ThreeSATInstance → FiniteVCTeam`, mapping empty CNFs to
the nonempty-clause satisfiable witness `satWitnessThreeSAT` so empty-team collapse is avoided. -/
def redThreeSATToVC (Φ : Computability.ThreeSATInstance) : FiniteVCTeam :=
  if Φ.clauses.isEmpty then rawRedThreeSATToVC Computability.satWitnessThreeSAT
  else rawRedThreeSATToVC Φ

lemma redThreeSATToVC_def (Φ : Computability.ThreeSATInstance) :
    redThreeSATToVC Φ =
      if Φ.clauses.isEmpty then rawRedThreeSATToVC Computability.satWitnessThreeSAT
      else rawRedThreeSATToVC Φ := rfl

private lemma literal_sat_of_row {Φ : Computability.ThreeSATInstance}
    {Y : FirstOrder.Team CoNPVar (Fin (3 + Φ.numVars + Φ.clauses.length + 1))}
    (hdep : ∀ s ∈ Y, ∀ s' ∈ Y, s .x = s' .x → s .y = s' .y)
    {g : FirstOrder.Assignment CoNPVar (Fin (3 + Φ.numVars + Φ.clauses.length + 1))} (hg : g ∈ Y)
    (l : Computability.ThreeSATLiteral Φ.numVars)
    (hx : g .x = ⟨4 + l.1.1, by omega⟩)
    (hy : g .y = ⟨cond l.2 1 0, by have := cond_one_zero_lt_two l.2; omega⟩) :
    (fun v : Fin Φ.numVars ↦
      by classical exact decide (∃ s ∈ Y, s .x = ⟨4 + v.1, by omega⟩ ∧
        s .y = ⟨1, by omega⟩)) l.1 = l.2 := by
  classical
  cases hl : l.2
  · simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro s hs hsx hsy
    have hxy : (g .y).1 = (s .y).1 := congrArg Fin.val (hdep g hg s hs (hx.trans hsx.symm))
    rw [hy, hsy] at hxy
    dsimp only at hxy
    rw [hl] at hxy
    cases hxy
  · simp only [decide_eq_true_eq]
    refine ⟨g, hg, hx, Fin.ext ?_⟩
    rw [hy]
    dsimp only
    rw [hl]
    rfl

private lemma rawRedThreeSATToVC_spec {Φ : Computability.ThreeSATInstance}
    (hne : 0 < Φ.clauses.length) :
    Φ ∉ Computability.threeSATLanguage ↔ rawRedThreeSATToVC Φ ∈ inqBTCoNPLang := by
  rw [← not_iff_not, not_not, Computability.mem_threeSATLanguage_iff,
    Computability.ThreeSATInstance.isSatisfiable_iff, mem_inqBTCoNPLang_iff_forall_subteam]
  push Not
  constructor
  · rintro ⟨τ, hτ⟩
    let inst := rawRedThreeSATToVC Φ
    let Y : FirstOrder.Team CoNPVar (Fin (inst.sizePred + 1)) :=
      { g ∈ inst.toTeam | ∃ v : Fin Φ.numVars,
        g .x = ⟨4 + v.1, by dsimp only [inst, rawRedThreeSATToVC]; omega⟩ ∧
        g .y = ⟨cond (τ v) 1 0, cond_one_zero_lt_sizePred Φ (τ v)⟩ }
    have hY_sub : Y ⊆ inst.toTeam := fun _ hg ↦ hg.1
    have hclause_witness : ∀ (i : Fin Φ.clauses.length),
        ∃ g ∈ Y, g .z = ⟨4 + Φ.numVars + i.1, by dsimp only [inst, rawRedThreeSATToVC]; omega⟩ :=
      fun i ↦ by
      let c := Φ.clauses[i.1]'i.2
      have hc := Computability.ThreeSATClause.satisfies_iff.mp (hτ c (List.getElem_mem i.2))
      have hmk : ∀ (pos : ℕ) (hpos : pos < inst.sizePred + 1)
          (l : Computability.ThreeSATLiteral Φ.numVars)
          (hrow : (⟨4 + Φ.numVars + i.1, by dsimp only [inst, rawRedThreeSATToVC]; omega⟩,
            ⟨pos, hpos⟩, ⟨4 + l.1.1, by dsimp only [inst, rawRedThreeSATToVC]; omega⟩,
            ⟨cond l.2 1 0, cond_one_zero_lt_sizePred Φ l.2⟩) ∈ inst.rows)
          (hl : τ l.1 = l.2),
          ∃ g ∈ Y, g .z =
            ⟨4 + Φ.numVars + i.1, by dsimp only [inst, rawRedThreeSATToVC]; omega⟩ := by
        intro pos hpos l hrow hl
        refine ⟨rowToAssign _, ⟨⟨_, hrow, rfl⟩, l.1, rfl, ?_⟩, rfl⟩
        exact Fin.ext (congrArg (fun b ↦ (cond b 1 0 : ℕ)) hl.symm)
      rcases hc with h1 | h2 | h3
      · exact hmk 1 (by dsimp only [inst, rawRedThreeSATToVC]; omega) c.1
          (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_cons_self⟩) h1
      · exact hmk 2 (by dsimp only [inst, rawRedThreeSATToVC]; omega) c.2.1
          (List.mem_flatMap.mpr
            ⟨i, List.mem_finRange i, List.mem_cons_of_mem _ List.mem_cons_self⟩) h2
      · exact hmk 3 (by dsimp only [inst, rawRedThreeSATToVC]; omega) c.2.2
          (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩) h3
    refine ⟨Y, hY_sub, ?_, ?_, ?_⟩
    · obtain ⟨g, hg, _⟩ := hclause_witness ⟨0, hne⟩; exact ⟨g, hg⟩
    · rintro s ⟨_, v₁, hsx, hsy⟩ s' ⟨_, v₂, hs'x, hs'y⟩ hxeq
      have hv12 : v₁ = v₂ := Fin.ext (by
        have hv := congrArg Fin.val (hsx.symm.trans (hxeq.trans hs'x))
        dsimp only at hv; omega)
      subst hv12; exact hsy.trans hs'y.symm
    · intro d hd
      have hd_ge : 4 + Φ.numVars ≤ d.1 := by simpa [inst, rawRedThreeSATToVC] using hd
      have hd_lt : d.1 < 4 + Φ.numVars + Φ.clauses.length := by
        have := d.2; simp only [rawRedThreeSATToVC] at this; omega
      let i : Fin Φ.clauses.length := ⟨d.1 - (4 + Φ.numVars), by omega⟩
      obtain ⟨g, hg, hgz⟩ := hclause_witness i
      refine ⟨g, hg, hgz.trans (Fin.ext ?_)⟩
      dsimp only [i]; omega
  · rintro ⟨Y, hYsub, _, hYdep, hYC⟩
    classical
    let τ : Fin Φ.numVars → Bool := fun v ↦
      decide (∃ s ∈ Y, s .x = ⟨4 + v.1, by simp [rawRedThreeSATToVC]; omega⟩ ∧
        s .y = ⟨1, by simp [rawRedThreeSATToVC]⟩)
    refine ⟨τ, fun c hc ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    let d : Fin ((rawRedThreeSATToVC Φ).sizePred + 1) :=
      ⟨4 + Φ.numVars + i, by simp [rawRedThreeSATToVC]; omega⟩
    have hCd : (rawRedThreeSATToVC Φ).CPred d = true := by simp [rawRedThreeSATToVC, d]
    obtain ⟨g, hgY, hgz⟩ := hYC d hCd
    obtain ⟨r, hr, rfl⟩ := hYsub hgY
    let r' : Fin (3 + Φ.numVars + Φ.clauses.length + 1) ×
        Fin (3 + Φ.numVars + Φ.clauses.length + 1) ×
        Fin (3 + Φ.numVars + Φ.clauses.length + 1) ×
        Fin (3 + Φ.numVars + Φ.clauses.length + 1) := r
    obtain ⟨j, hrj⟩ := mem_rows_rawRedThreeSATToVC (r := r') hr
    have hji : j.1 = i := by
      have hrz : r'.1.1 = d.1 := congrArg Fin.val hgz
      rcases hrj with h1 | h2 | h3
      · rw [h1] at hrz; dsimp only [d] at hrz; omega
      · rw [h2] at hrz; dsimp only [d] at hrz; omega
      · rw [h3] at hrz; dsimp only [d] at hrz; omega
    have hcj : Φ.clauses[j.1]'j.2 = Φ.clauses[i]'hi := by congr 1
    rw [Computability.ThreeSATClause.satisfies_iff]
    rcases hrj with h1 | h2 | h3
    · exact Or.inl (hcj ▸ literal_sat_of_row hYdep hgY (Φ.clauses[j.1]'j.2).1
        (congrArg (fun t ↦ t.2.2.1) h1) (congrArg (fun t ↦ t.2.2.2) h1))
    · exact Or.inr (Or.inl (hcj ▸ literal_sat_of_row hYdep hgY (Φ.clauses[j.1]'j.2).2.1
        (congrArg (fun t ↦ t.2.2.1) h2) (congrArg (fun t ↦ t.2.2.2) h2)))
    · exact Or.inr (Or.inr (hcj ▸ literal_sat_of_row hYdep hgY (Φ.clauses[j.1]'j.2).2.2
        (congrArg (fun t ↦ t.2.2.1) h3) (congrArg (fun t ↦ t.2.2.2) h3)))

/-- **Reduction Specification**: `Φ ∉ threeSATLanguage ↔ redThreeSATToVC Φ ∈ inqBTCoNPLang`. -/
theorem redThreeSATToVC_spec (Φ : Computability.ThreeSATInstance) :
    Φ ∉ Computability.threeSATLanguage ↔ redThreeSATToVC Φ ∈ inqBTCoNPLang := by
  rw [redThreeSATToVC_def]
  by_cases hempty : Φ.clauses.isEmpty
  · rw [ite_eq_left hempty]
    have hnil : Φ.clauses = [] := List.isEmpty_iff.mp hempty
    have hsat : Φ ∈ Computability.threeSATLanguage :=
      ⟨fun _ ↦ false, fun _ hc ↦ by simp [hnil] at hc⟩
    have hne : 0 < Computability.satWitnessThreeSAT.clauses.length := by decide
    have hspec := (rawRedThreeSATToVC_spec hne).symm
    simp only [hsat, not_true_eq_false, false_iff]
    exact hspec.not.mpr (not_not.mpr Computability.satWitnessThreeSAT_mem)
  · rw [ite_eq_right hempty]
    have hne : 0 < Φ.clauses.length := List.length_pos_iff.mpr (by simpa using hempty)
    exact rawRedThreeSATToVC_spec hne

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]
  exact List.flatMap_congr fun i _ ↦ h i

private def encLitRow (z u x y : ℕ) : List Bool :=
  Computability.encodeUnaryNat z ++ Computability.encodeUnaryNat u ++
    Computability.encodeUnaryNat x ++ Computability.encodeUnaryNat y

private lemma pencLitRow {α αΓ : Type} {ea : α → List αΓ} {z u x y : α → ℕ}
    (hz : Computability.ComputableInPolyTime ea Computability.unaryUnit z)
    (hu : Computability.ComputableInPolyTime ea Computability.unaryUnit u)
    (hx : Computability.ComputableInPolyTime ea Computability.unaryUnit x)
    (hy : Computability.ComputableInPolyTime ea Computability.unaryUnit y) :
    Computability.ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ encLitRow (z a) (u a) (x a) (y a)) :=
  papp (papp (papp (hz.comp Computability.computableInPolyTime_encodeUnaryNat)
      (hu.comp Computability.computableInPolyTime_encodeUnaryNat))
    (hx.comp Computability.computableInPolyTime_encodeUnaryNat))
    (hy.comp Computability.computableInPolyTime_encodeUnaryNat)

private lemma encode_rawRedThreeSATToVC (Φ : Computability.ThreeSATInstance) :
    encodeFiniteVCTeam (rawRedThreeSATToVC Φ) =
      Computability.encodeUnaryNat (3 + Φ.numVars + Φ.clauses.length) ++
        Computability.encodeUnaryNat (3 * Φ.clauses.length) ++
        ((List.range (4 + Φ.numVars + Φ.clauses.length)).flatMap fun d ↦
          if decide (4 ≤ d) && decide (d < 4 + Φ.numVars) then [true, false] else [false]) ++
        ((List.range (4 + Φ.numVars + Φ.clauses.length)).flatMap fun d ↦
          if decide (4 + Φ.numVars ≤ d) then [true, false] else [false]) ++
        ((List.range Φ.clauses.length).flatMap fun j ↦
          encLitRow (4 + Φ.numVars + j) 1 (4 + Computability.clauseLit1Var Φ j)
            (if Computability.clauseLit1Pol Φ j = true then 1 else 0) ++
          encLitRow (4 + Φ.numVars + j) 2 (4 + Computability.clauseLit2Var Φ j)
            (if Computability.clauseLit2Pol Φ j = true then 1 else 0) ++
          encLitRow (4 + Φ.numVars + j) 3 (4 + Computability.clauseLit3Var Φ j)
            (if Computability.clauseLit3Pol Φ j = true then 1 else 0)) := by
  let inst := rawRedThreeSATToVC Φ
  have hsz : inst.sizePred + 1 = 4 + Φ.numVars + Φ.clauses.length := by
    simp [inst, rawRedThreeSATToVC]; omega
  have hV :
      ((List.finRange (inst.sizePred + 1)).map fun i ↦
        cond (inst.VPred i) 1 0).flatMap Computability.encodeUnaryNat =
      (List.range (4 + Φ.numVars + Φ.clauses.length)).flatMap fun d ↦
        if decide (4 ≤ d) && decide (d < 4 + Φ.numVars) then [true, false] else [false] := by
    rw [List.flatMap_map, flatMap_finRange_eq_range (inst.sizePred + 1) _
      (fun d ↦ if decide (4 ≤ d) && decide (d < 4 + Φ.numVars) then [true, false] else [false])
      (fun i ↦ ?_), hsz]
    by_cases h4 : 4 ≤ i.1 <;> by_cases hlt : i.1 < 4 + Φ.numVars <;>
      simp [inst, rawRedThreeSATToVC, h4, hlt, Computability.encodeUnaryNat_def]
  have hC :
      ((List.finRange (inst.sizePred + 1)).map fun i ↦
        cond (inst.CPred i) 1 0).flatMap Computability.encodeUnaryNat =
      (List.range (4 + Φ.numVars + Φ.clauses.length)).flatMap fun d ↦
        if decide (4 + Φ.numVars ≤ d) then [true, false] else [false] := by
    rw [List.flatMap_map, flatMap_finRange_eq_range (inst.sizePred + 1) _
      (fun d ↦ if decide (4 + Φ.numVars ≤ d) then [true, false] else [false])
      (fun i ↦ ?_), hsz]
    by_cases h : 4 + Φ.numVars ≤ i.1 <;>
      simp [inst, rawRedThreeSATToVC, h, Computability.encodeUnaryNat_def]
  have hR :
      (inst.rows.flatMap fun r ↦ [r.1.1, r.2.1.1, r.2.2.1.1, r.2.2.2.1]).flatMap
        Computability.encodeUnaryNat =
      (List.range Φ.clauses.length).flatMap fun j ↦
        encLitRow (4 + Φ.numVars + j) 1 (4 + Computability.clauseLit1Var Φ j)
          (if Computability.clauseLit1Pol Φ j = true then 1 else 0) ++
        encLitRow (4 + Φ.numVars + j) 2 (4 + Computability.clauseLit2Var Φ j)
          (if Computability.clauseLit2Pol Φ j = true then 1 else 0) ++
        encLitRow (4 + Φ.numVars + j) 3 (4 + Computability.clauseLit3Var Φ j)
          (if Computability.clauseLit3Pol Φ j = true then 1 else 0) := by
    dsimp only [inst, rawRedThreeSATToVC]
    rw [List.flatMap_assoc, List.flatMap_assoc]
    refine flatMap_finRange_eq_range Φ.clauses.length _ _ fun i ↦ ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [Computability.clauseLit1Var_of_lt i.2, Computability.clauseLit1Pol_of_lt i.2,
      Computability.clauseLit2Var_of_lt i.2, Computability.clauseLit2Pol_of_lt i.2,
      Computability.clauseLit3Var_of_lt i.2, Computability.clauseLit3Pol_of_lt i.2]
    have hcb : ∀ b : Bool, cond b 1 0 = if b = true then 1 else 0 := fun b ↦ by cases b <;> rfl
    simp only [encLitRow, List.append_assoc, hcb]
  rw [encodeFiniteVCTeam_def, vcTokens_def, List.flatMap_append, List.flatMap_append,
    List.flatMap_append, hV, hC, hR]
  have hhdr :
      ([inst.sizePred, inst.rows.length].flatMap Computability.encodeUnaryNat) =
        Computability.encodeUnaryNat (3 + Φ.numVars + Φ.clauses.length) ++
          Computability.encodeUnaryNat (3 * Φ.clauses.length) := by
    simp [inst, rawRedThreeSATToVC, Nat.mul_comm]
  rw [hhdr]

/-- The reduction `redThreeSATToVC` is computable in polynomial time. -/
theorem computableInPolyTime_redThreeSATToVC :
    Computability.ComputableInPolyTime Computability.encodeThreeSAT encodeFiniteVCTeam
      redThreeSATToVC := by
  open Computability in
  have hn := computableInPolyTime_numVars_threeSAT
  have hm := computableInPolyTime_numClauses_threeSAT
  have hN := padd (padd (pconst 4) hn) hm
  have hhdr1 := (padd (padd (pconst 3) hn) hm).comp computableInPolyTime_encodeUnaryNat
  have hhdr2 := (pmul (pconst 3) hm).comp computableInPolyTime_encodeUnaryNat
  have hV := hN.build_flatMap_bool
    (ComputableInPolyTime.ite
      ((ple (pconst 4) psnd).and (plt psnd (padd (pconst 4) (pfst.comp hn))))
      (pconst (eb := (id : List Bool → List Bool)) [true, false])
      (pconst (eb := (id : List Bool → List Bool)) [false]))
  have hC := hN.build_flatMap_bool
    (ComputableInPolyTime.ite (ple (padd (pconst 4) (pfst.comp hn)) psnd)
      (pconst (eb := (id : List Bool → List Bool)) [true, false])
      (pconst (eb := (id : List Bool → List Bool)) [false]))
  have hz := padd (padd (pconst 4) (pfst.comp hn)) psnd
  have hr1 := pencLitRow hz (pconst 1) (padd (pconst 4) computableInPolyTime_clauseLit1Var)
    (ComputableInPolyTime.ite computableInPolyTime_clauseLit1Pol (pconst 1) (pconst 0))
  have hr2 := pencLitRow hz (pconst 2) (padd (pconst 4) computableInPolyTime_clauseLit2Var)
    (ComputableInPolyTime.ite computableInPolyTime_clauseLit2Pol (pconst 1) (pconst 0))
  have hr3 := pencLitRow hz (pconst 3) (padd (pconst 4) computableInPolyTime_clauseLit3Var)
    (ComputableInPolyTime.ite computableInPolyTime_clauseLit3Pol (pconst 1) (pconst 0))
  have hR := hm.build_flatMap_bool (papp (papp hr1 hr2) hr3)
  have hraw := papp (papp (papp (papp hhdr1 hhdr2) hV) hC) hR
  have hempty : ComputableInPolyTime encodeThreeSAT encodeBool (fun Φ ↦ Φ.clauses.isEmpty) :=
    (peq hm (pconst 0)).of_eq fun Φ ↦ by cases Φ.clauses <;> rfl
  refine (ComputableInPolyTime.ite hempty
    (pconst (encodeFiniteVCTeam (rawRedThreeSATToVC satWitnessThreeSAT))) hraw).of_encode_eq
      fun Φ ↦ ?_
  rw [redThreeSATToVC_def]
  by_cases h : Φ.clauses.isEmpty
  · simp [h]
  · dsimp only
    rw [ite_eq_right h, ite_eq_right h]
    exact encode_rawRedThreeSATToVC Φ

/-- Polynomial-time many-one reduction from `threeSATLanguageᶜ` to `inqBTCoNPLang`. -/
theorem polyTimeManyOneReducible_compl_threeSAT_inqBTCoNP :
    Computability.PolyTimeManyOneReducible Computability.encodeThreeSAT encodeFiniteVCTeam
      Computability.threeSATLanguageᶜ inqBTCoNPLang :=
  Computability.polyTimeManyOneReducible_iff.mpr
    ⟨redThreeSATToVC, computableInPolyTime_redThreeSATToVC, fun Φ ↦ by
      rw [Set.mem_compl_iff]; exact redThreeSATToVC_spec Φ⟩

/-! ### 2. $\mathrm{coNP}$-Hardness and Non-Triviality Witnesses -/

/-- **Theorem 3 ($\mathrm{coNP}$-Hardness)**: every language in `InCoNP e` (over any finite input
alphabet) polynomial-time many-one reduces to `inqBTCoNPLang`. -/
theorem theorem3_coNPHard {α αΓ : Type} [Finite αΓ] (e : α → List αΓ) :
    ∀ L : Set α, Computability.InCoNP e L →
      Computability.PolyTimeManyOneReducible e encodeFiniteVCTeam L inqBTCoNPLang := by
  intro L hL
  have hNP : Computability.InNP e Lᶜ := Computability.inCoNP_iff_compl_inNP.mp hL
  have h3 := Computability.polyTimeManyOneReducible_of_inNP_threeSAT hNP
  rcases Computability.polyTimeManyOneReducible_iff.mp h3 with ⟨f, hf, hmem⟩
  have h3c : Computability.PolyTimeManyOneReducible e Computability.encodeThreeSAT
      L Computability.threeSATLanguageᶜ :=
    Computability.polyTimeManyOneReducible_iff.mpr ⟨f, hf, fun x ↦ by
      simpa [Set.mem_compl_iff] using not_congr (hmem x)⟩
  exact h3c.trans polyTimeManyOneReducible_compl_threeSAT_inqBTCoNP

/-- **Non-triviality of `inqBTCoNPLang`**: `unsatWitnessThreeSAT` maps into `inqBTCoNPLang` and
`satWitnessThreeSAT` maps outside `inqBTCoNPLang`. -/
theorem theorem3_non_trivial :
    redThreeSATToVC Computability.unsatWitnessThreeSAT ∈ inqBTCoNPLang ∧
      redThreeSATToVC Computability.satWitnessThreeSAT ∉ inqBTCoNPLang :=
  ⟨(redThreeSATToVC_spec _).mp Computability.unsatWitnessThreeSAT_not_mem,
   fun h ↦ ((redThreeSATToVC_spec _).mpr h) Computability.satWitnessThreeSAT_mem⟩

end Papers.arxiv_2603_08646
