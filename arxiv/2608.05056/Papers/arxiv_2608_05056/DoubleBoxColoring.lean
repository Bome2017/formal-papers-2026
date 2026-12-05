module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Araujo-Pardo, Cristina Dalfó,
   Mónica Reyes, "On the achromatic index of Johnson graphs $J(n,2)$", arXiv:2608.05056 (v1),
   https://arxiv.org/abs/2608.05056v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.AchromaticIndex
public import Papers.arxiv_2608_05056.EvenBoxes

/-!
# Double-Box Complete Proper Edge-Coloring Engine for Even $n \ge 6$

This module formalizes the parameterized double-box edge-coloring construction and its properness
and completeness proofs on `johnsonGraph (ZMod n) 2` for even `n ≥ 6` from Araujo-Pardo, Dalfó,
and Reyes, *On the achromatic index of Johnson graphs $J(n, 2)$* (`arXiv:2608.05056v1`,
Subsection 2.1, lines 709–959):

1. **Parameterized double-box edge-coloring `doubleBoxColoring`**:
   Given `m` extra colors, target vertices `specTarget i₀ hi₀ s : boxVerts heven i₀`, and color
   assignments `specColor i₀ s : Fin m` for each double-box $\mathcal{DB}_{i_0, p(i_0)}$:
   - every box edge in $B_r$ receives its `1`-factorization color `Sum.inl (r, k)`;
   - the two designated central edges `doubleBoxEdge heven i₀ s (specTarget i₀ hi₀ s)` receive the
     special colors `Sum.inr (specColor i₀ s)`;
   - the remaining $n - 3$ central edges on side $s$ reuse the $n - 3$ colors of the opposite box
     $B_{p(r)}$ via `doubleBoxEquiv`.
2. **Special color-class characterization, properness, and completeness**:
   Characterizes the special color classes `Sum.inr q` (`doubleBoxColoring_eq_inr_iff`), proves
   properness (`isProperEdgeColoring_doubleBoxColoring`) at both central and noncentral vertices
   (matching the four incident-edge types in Subsection 2.1), proves completeness
   (`isCompleteEdgeColoring_doubleBoxColoring`), and transfers complete edge-colorability from
   `johnsonGraph (ZMod n) 2` to `johnsonGraph (Fin n) 2`
   (`isCompletelyEdgeColorable_johnsonGraph_fin_of_zmod`).

## Main declarations

- **Double-box coloring and evaluation rules**:
  `Papers.arxiv_2608_05056.doubleBoxColoring`,
  `Papers.arxiv_2608_05056.doubleBoxColoring_box`,
  `Papers.arxiv_2608_05056.doubleBoxColoring_special`,
  `Papers.arxiv_2608_05056.doubleBoxColoring_reused`,
  `Papers.arxiv_2608_05056.doubleBoxColoring_eq_inr_iff`.
- **Properness, completeness, and transfer to `Fin n`**:
  `Papers.arxiv_2608_05056.isProperEdgeColoring_doubleBoxColoring`,
  `Papers.arxiv_2608_05056.isCompleteEdgeColoring_doubleBoxColoring`,
  `Papers.arxiv_2608_05056.isCompletelyEdgeColorable_johnsonGraph_fin_of_zmod`.

## Source correspondence

Corresponds to `FINALOnlyJhonsonGraphs_250726_.tex`
(`arXiv:2608.05056v1`), Subsection 2.1 (lines 709–959):
- Double-box edge-coloring rules (lines 721–764, 905–921):
  `Papers.arxiv_2608_05056.doubleBoxColoring`,
  `Papers.arxiv_2608_05056.doubleBoxColoring_box`,
  `Papers.arxiv_2608_05056.doubleBoxColoring_special`,
  `Papers.arxiv_2608_05056.doubleBoxColoring_reused`,
  `Papers.arxiv_2608_05056.doubleBoxColoring_eq_inr_iff`.
- Properness at central and noncentral vertices (lines 787–852, 939–945):
  `Papers.arxiv_2608_05056.isProperEdgeColoring_doubleBoxColoring`.
- Completeness across intra-box, paired-box, cross-double-box, and special color pairs
  (lines 854–894, 949–959):
  `Papers.arxiv_2608_05056.isCompleteEdgeColoring_doubleBoxColoring`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_05056

open Finset SimpleGraph

section DoubleBoxConstruction

section WithSpec

variable {n : ℕ} (hn : 6 ≤ n) [NeZero n] (heven : Even n) (m : ℕ)
  (specTarget : ∀ i₀ : ZMod n,
    ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀ = 0 → Bool → boxVerts heven i₀)
  (specColor : ZMod n → Bool → Fin m)

private noncomputable def doubleBoxAssign (i₀ : ZMod n)
    (hi₀ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀ = 0)
    (s : Bool) (rPair j₀ : ZMod n) (hj₀ : j₀ ≠ i₀ ∧ j₀ ≠ evenPair heven i₀) :
    (ZMod n × Fin (n - 3)) ⊕ Fin m :=
  let j : boxVerts heven i₀ := ⟨j₀, hj₀⟩
  let t : boxVerts heven i₀ := specTarget i₀ hi₀ s
  if hjt : j = t then Sum.inr (specColor i₀ s)
  else Sum.inl (rPair, doubleBoxEquiv hn heven i₀ t ⟨j, hjt⟩)

private lemma doubleBoxAssign_eq_of_eq {i₀₁ i₀₂ : ZMod n}
    (hi₀₁ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀₁ = 0)
    (hi₀₂ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀₂ = 0)
    {s₁ s₂ : Bool} {rp₁ rp₂ j₀ : ZMod n}
    {h₁ : j₀ ≠ i₀₁ ∧ j₀ ≠ evenPair heven i₀₁} {h₂ : j₀ ≠ i₀₂ ∧ j₀ ≠ evenPair heven i₀₂}
    (hi : i₀₁ = i₀₂) (hs : s₁ = s₂) (hrp : rp₁ = rp₂) :
    doubleBoxAssign hn heven m specTarget specColor i₀₁ hi₀₁ s₁ rp₁ j₀ h₁ =
      doubleBoxAssign hn heven m specTarget specColor i₀₂ hi₀₂ s₂ rp₂ j₀ h₂ := by
  subst hi; subst hs; subst hrp; rfl

private lemma doubleBoxAssign_pos {i₀ : ZMod n}
    (hi₀ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀ = 0)
    {s : Bool} {rp : ZMod n} {j : boxVerts heven i₀} (h : j = specTarget i₀ hi₀ s) :
    doubleBoxAssign hn heven m specTarget specColor i₀ hi₀ s rp j.1 j.2 =
      Sum.inr (specColor i₀ s) := by
  dsimp only [doubleBoxAssign]
  split_ifs with hjt
  · rfl
  · exact absurd h hjt

private lemma doubleBoxAssign_neg {i₀ : ZMod n}
    (hi₀ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀ = 0)
    {s : Bool} {rp : ZMod n} {j : boxVerts heven i₀} (h : j ≠ specTarget i₀ hi₀ s) :
    doubleBoxAssign hn heven m specTarget specColor i₀ hi₀ s rp j.1 j.2 =
      Sum.inl (rp, doubleBoxEquiv hn heven i₀ (specTarget i₀ hi₀ s) ⟨j, h⟩) := by
  dsimp only [doubleBoxAssign]
  split_ifs with hjt
  · exact absurd hjt h
  · rfl

private noncomputable def doubleBoxColoringAux
    (p : Σ r : ZMod n, (⊤ : SimpleGraph {x : ZMod n // x ≠ r}).edgeSet) :
    (ZMod n × Fin (n - 3)) ⊕ Fin m :=
  let r := p.1
  let f := p.2
  if hf : ⟨evenPair heven r, evenPair_ne heven r⟩ ∈ (f : Sym2 {x : ZMod n // x ≠ r}) then
    have hj₀_ne : Sym2.Mem.other hf ≠ ⟨evenPair heven r, evenPair_ne heven r⟩ := by
      intro h
      have hdiag := not_isDiag_of_mem_edgeSet _ f.2
      rw [← Sym2.other_spec hf, h, Sym2.mk_isDiag_iff] at hdiag
      exact hdiag rfl
    have hj₀ : (Sym2.Mem.other hf).1 ≠ evenCenter heven r ∧
        (Sym2.Mem.other hf).1 ≠ evenPair heven (evenCenter heven r) :=
      (mem_boxVerts_evenCenter heven r _).mpr
        ⟨(Sym2.Mem.other hf).2, fun h ↦ hj₀_ne (Subtype.ext h)⟩
    doubleBoxAssign hn heven m specTarget specColor (evenCenter heven r)
      (castHom_evenCenter heven r) (decide (r ≠ evenCenter heven r)) (evenPair heven r)
      (Sym2.Mem.other hf).1 hj₀
  else
    Sum.inl (r, (isKFactorization_evenBoxFactorization hn heven r).lineGraphColoring
      (fiberEdgeToBox hn heven r f hf))

/-- Parameterized double-box edge-coloring of `johnsonGraph (ZMod n) 2` for even `n ≥ 6`, combining
the $n(n - 3)$ box colors `ZMod n × Fin (n - 3)` with `m` special central-edge colors `Fin m`. -/
noncomputable def doubleBoxColoring :
    (johnsonGraph (ZMod n) 2).EdgeLabeling ((ZMod n × Fin (n - 3)) ⊕ Fin m) :=
  fun e ↦ doubleBoxColoringAux hn heven m specTarget specColor (johnsonTwoEdgeEquiv (ZMod n) e)

private lemma doubleBoxColoringAux_of_notMem {r : ZMod n}
    {f : (⊤ : SimpleGraph {x : ZMod n // x ≠ r}).edgeSet}
    (hf : ⟨evenPair heven r, evenPair_ne heven r⟩ ∉ (f : Sym2 {x : ZMod n // x ≠ r})) :
    doubleBoxColoringAux hn heven m specTarget specColor ⟨r, f⟩ =
      Sum.inl (r, (isKFactorization_evenBoxFactorization hn heven r).lineGraphColoring
        (fiberEdgeToBox hn heven r f hf)) := by
  dsimp only [doubleBoxColoringAux]
  split_ifs with hmem
  · exact absurd hmem hf
  · rfl

/-- On any edge inside the box $B_r$, `doubleBoxColoring` assigns its `1`-factorization color
`Sum.inl (r, k)`. -/
theorem doubleBoxColoring_box (r : ZMod n)
    (eBox : (⊤ : SimpleGraph (boxVerts heven r)).edgeSet) :
    doubleBoxColoring hn heven m specTarget specColor
        ((johnsonTwoEdgeEquiv (ZMod n)).symm ⟨r, boxEdgeToFiber heven r eBox⟩) =
      Sum.inl (r, (isKFactorization_evenBoxFactorization hn heven r).lineGraphColoring eBox) := by
  dsimp only [doubleBoxColoring]
  rw [(johnsonTwoEdgeEquiv (ZMod n)).apply_symm_apply,
    doubleBoxColoringAux_of_notMem hn heven m specTarget specColor
      (pr_notMem_boxEdgeToFiber heven r eBox),
    fiberEdgeToBox_boxEdgeToFiber]

private lemma doubleBoxColoring_db (i₀ : ZMod n)
    (hi₀ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀ = 0)
    (s : Bool) (j : boxVerts heven i₀) :
    doubleBoxColoring hn heven m specTarget specColor (doubleBoxEdge heven i₀ s j) =
      doubleBoxAssign hn heven m specTarget specColor i₀ hi₀ s
        (evenPair heven (if s then evenPair heven i₀ else i₀)) j.1 j.2 := by
  rw [doubleBoxColoring, doubleBoxEdge_def, (johnsonTwoEdgeEquiv (ZMod n)).apply_symm_apply]
  let r := if s then evenPair heven i₀ else i₀
  have hjr : j.1 ≠ r := by dsimp only [r]; cases s <;> [exact j.2.1; exact j.2.2]
  have hf : ⟨evenPair heven r, evenPair_ne heven r⟩ ∈
      (doubleBoxFiberEdge heven i₀ s j : Sym2 {x : ZMod n // x ≠ r}) := by
    rw [doubleBoxFiberEdge_val]
    exact Sym2.mem_mk_left _ _
  have hmem_aux : ∀ (f : (⊤ : SimpleGraph {x : ZMod n // x ≠ r}).edgeSet)
      (hf' : ⟨evenPair heven r, evenPair_ne heven r⟩ ∈ (f : Sym2 {x : ZMod n // x ≠ r})),
      (f : Sym2 {x : ZMod n // x ≠ r}) = s(⟨evenPair heven r, evenPair_ne heven r⟩, ⟨j.1, hjr⟩) →
      doubleBoxColoringAux hn heven m specTarget specColor ⟨r, f⟩ =
        doubleBoxAssign hn heven m specTarget specColor i₀ hi₀ s (evenPair heven r) j.1 j.2 := by
    intro f hf' hfeq
    dsimp only [doubleBoxColoringAux]
    split_ifs with hmem
    swap
    · exact absurd hf' hmem
    have hother : (Sym2.Mem.other hmem).1 = j.1 := by
      have ho : Sym2.Mem.other hmem = ⟨j.1, hjr⟩ := by
        rw [← Sym2.congr_right, Sym2.other_spec hmem, hfeq]
      exact congrArg Subtype.val ho
    have hcent : evenCenter heven r = i₀ := by
      dsimp only [r]
      cases s <;> simp [evenCenter_evenPair, evenCenter_eq_self_of_castHom_eq_zero heven hi₀]
    have hs : decide (r ≠ evenCenter heven r) = s := by
      rw [hcent]; dsimp only [r]; cases s <;> simp [evenPair_ne]
    simp only [hother]
    exact doubleBoxAssign_eq_of_eq hn heven m specTarget specColor _ hi₀ hcent hs rfl
  exact hmem_aux (doubleBoxFiberEdge heven i₀ s j) hf (doubleBoxFiberEdge_val heven i₀ s j)

/-- On the designated special central edge on side `s` of double-box $\mathcal{DB}_{i_0, p(i_0)}$,
`doubleBoxColoring` assigns the special color `Sum.inr (specColor i₀ s)`. -/
theorem doubleBoxColoring_special (i₀ : ZMod n)
    (hi₀ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀ = 0) (s : Bool) :
    doubleBoxColoring hn heven m specTarget specColor
        (doubleBoxEdge heven i₀ s (specTarget i₀ hi₀ s)) =
      Sum.inr (specColor i₀ s) := by
  rw [doubleBoxColoring_db]
  exact doubleBoxAssign_pos hn heven m specTarget specColor hi₀ rfl

/-- On the `k`-th remaining central edge on side `s` of double-box $\mathcal{DB}_{i_0, p(i_0)}$,
`doubleBoxColoring` reuses the `k`-th color of the opposite box. -/
theorem doubleBoxColoring_reused (i₀ : ZMod n)
    (hi₀ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀ = 0)
    (s : Bool) (k : Fin (n - 3)) :
    doubleBoxColoring hn heven m specTarget specColor
        (doubleBoxEdge heven i₀ s ((doubleBoxEquiv hn heven i₀ (specTarget i₀ hi₀ s)).symm k).1) =
      Sum.inl (evenPair heven (if s then evenPair heven i₀ else i₀), k) := by
  let t := specTarget i₀ hi₀ s
  let j := ((doubleBoxEquiv hn heven i₀ t).symm k).1
  rw [doubleBoxColoring_db hn heven m specTarget specColor i₀ hi₀]
  have hne : j ≠ t := ((doubleBoxEquiv hn heven i₀ t).symm k).2
  rw [doubleBoxAssign_neg hn heven m specTarget specColor hi₀ hne]
  simp [j, t]

private lemma doubleBoxEdge_of_incident_central {i₀ : ZMod n}
    (hi₀ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀ = 0)
    {e : (johnsonGraph (ZMod n) 2).edgeSet}
    (hv : pairSubtype (evenPair_ne heven i₀).symm ∈
      (e : Sym2 {s : Finset (ZMod n) // s.card = 2})) :
    ∃ (s : Bool) (j : boxVerts heven i₀),
      e = doubleBoxEdge heven i₀ s j ∧
      doubleBoxColoring hn heven m specTarget specColor e =
        doubleBoxAssign hn heven m specTarget specColor i₀ hi₀ s
          (evenPair heven (if s then evenPair heven i₀ else i₀)) j.1 j.2 := by
  obtain ⟨r, f, hp⟩ : ∃ r f, johnsonTwoEdgeEquiv (ZMod n) e = ⟨r, f⟩ := ⟨_, _, Sigma.eta _⟩
  have he_symm : e = (johnsonTwoEdgeEquiv (ZMod n)).symm ⟨r, f⟩ :=
    (Equiv.eq_symm_apply (johnsonTwoEdgeEquiv (ZMod n))).mpr hp
  have hr_mem : r ∈ (pairSubtype (evenPair_ne heven i₀).symm).1 := by
    have hfst := johnsonTwoEdgeEquiv_fst_mem_of_mem hv
    rwa [hp] at hfst
  have hcent : evenCenter heven r = i₀ := by
    rw [pairSubtype_val] at hr_mem
    rcases Finset.mem_insert.mp hr_mem with rfl | hr_p
    · exact evenCenter_eq_self_of_castHom_eq_zero heven hi₀
    · rw [Finset.mem_singleton.mp hr_p, evenCenter_evenPair]
      exact evenCenter_eq_self_of_castHom_eq_zero heven hi₀
  have hv_r : pairSubtype (evenPair_ne heven r).symm = pairSubtype (evenPair_ne heven i₀).symm :=
    (pairSubtype_evenPair_eq_iff heven r i₀).mpr
      (hcent.trans (evenCenter_eq_self_of_castHom_eq_zero heven hi₀).symm)
  have hf_mem : ⟨evenPair heven r, evenPair_ne heven r⟩ ∈ (f : Sym2 {x : ZMod n // x ≠ r}) :=
    mem_snd_of_mem_pairSubtype_of_johnsonTwoEdgeEquiv_eq (evenPair_ne heven r).symm hp
      (hv_r ▸ hv)
  have hj₀_ne : Sym2.Mem.other hf_mem ≠ ⟨evenPair heven r, evenPair_ne heven r⟩ := by
    intro h
    have hdiag := not_isDiag_of_mem_edgeSet _ f.2
    rw [← Sym2.other_spec hf_mem, h, Sym2.mk_isDiag_iff] at hdiag
    exact hdiag rfl
  have hj_box : (Sym2.Mem.other hf_mem).1 ≠ i₀ ∧
      (Sym2.Mem.other hf_mem).1 ≠ evenPair heven i₀ :=
    hcent ▸ (mem_boxVerts_evenCenter heven r _).mpr
      ⟨(Sym2.Mem.other hf_mem).2, fun h ↦ hj₀_ne (Subtype.ext h)⟩
  let j : boxVerts heven i₀ := ⟨(Sym2.Mem.other hf_mem).1, hj_box⟩
  let s := decide (r ≠ i₀)
  have hr_if : r = if s then evenPair heven i₀ else i₀ := by
    simpa [s, hcent] using doubleBox_evenCenter_self_if_side heven r
  have hf_other : (f : Sym2 {x : ZMod n // x ≠ r}) =
      s(⟨evenPair heven r, evenPair_ne heven r⟩, Sym2.Mem.other hf_mem) :=
    (Sym2.other_spec hf_mem).symm
  let r' := if s then evenPair heven i₀ else i₀
  have he_db : e = doubleBoxEdge heven i₀ s j := by
    rw [he_symm, doubleBoxEdge_def]
    refine johnsonTwoEdgeEquiv_symm_eq_of_val hf_other
      (doubleBoxFiberEdge_val heven i₀ s j) ?_ ?_
    · exact (pairSubtype_evenPair_eq_iff heven r r').mpr (by dsimp only [r']; rw [← hr_if])
    · apply Subtype.ext
      rw [pairSubtype_val, pairSubtype_val]
      change ({r, j.1} : Finset (ZMod n)) = {r', j.1}
      rw [hr_if]
  refine ⟨s, j, he_db, ?_⟩
  rw [he_db, doubleBoxColoring_db]

/-- Exact characterization of the special color class `Sum.inr q`: an edge receives color
`Sum.inr q` iff it is the designated special central edge of some double-box $\mathcal{DB}_{i_0}$
whose `specColor i₀ s` equals `q`. -/
theorem doubleBoxColoring_eq_inr_iff (e : (johnsonGraph (ZMod n) 2).edgeSet) (q : Fin m) :
    doubleBoxColoring hn heven m specTarget specColor e = Sum.inr q ↔
      ∃ (i₀ : ZMod n) (hi₀ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀ = 0)
        (s : Bool),
        specColor i₀ s = q ∧ e = doubleBoxEdge heven i₀ s (specTarget i₀ hi₀ s) := by
  constructor
  · intro hcol
    obtain ⟨r, f, hp⟩ : ∃ r f, johnsonTwoEdgeEquiv (ZMod n) e = ⟨r, f⟩ := ⟨_, _, Sigma.eta _⟩
    have he_symm : e = (johnsonTwoEdgeEquiv (ZMod n)).symm ⟨r, f⟩ :=
      (Equiv.eq_symm_apply (johnsonTwoEdgeEquiv (ZMod n))).mpr hp
    by_cases hf : ⟨evenPair heven r, evenPair_ne heven r⟩ ∈ (f : Sym2 {x : ZMod n // x ≠ r})
    · have hv_mem : pairSubtype (evenPair_ne heven (evenCenter heven r)).symm ∈
          (e : Sym2 {s : Finset (ZMod n) // s.card = 2}) := by
        have h1 : pairSubtype (evenPair_ne heven r).symm ∈
            (e : Sym2 {s : Finset (ZMod n) // s.card = 2}) := by
          rw [he_symm, mem_johnsonTwoEdgeEquiv_symm_iff]
          exact ⟨⟨evenPair heven r, evenPair_ne heven r⟩, hf, pairSubtype_val _⟩
        have h2 : pairSubtype (evenPair_ne heven (evenCenter heven r)).symm =
            pairSubtype (evenPair_ne heven r).symm :=
          (pairSubtype_evenPair_eq_iff heven _ r).mpr
            (evenCenter_eq_self_of_castHom_eq_zero heven (castHom_evenCenter heven r))
        rwa [h2]
      obtain ⟨s, j, he_db, hce⟩ := doubleBoxEdge_of_incident_central hn heven m specTarget
        specColor (castHom_evenCenter heven r) hv_mem
      rw [hce] at hcol
      by_cases hjt : j = specTarget (evenCenter heven r) (castHom_evenCenter heven r) s
      · rw [doubleBoxAssign_pos hn heven m specTarget specColor _ hjt] at hcol
        exact ⟨evenCenter heven r, castHom_evenCenter heven r, s, Sum.inr.inj hcol, hjt ▸ he_db⟩
      · rw [doubleBoxAssign_neg hn heven m specTarget specColor _ hjt] at hcol
        cases hcol
    · rw [doubleBoxColoring, hp,
        doubleBoxColoringAux_of_notMem hn heven m specTarget specColor hf] at hcol
      cases hcol
  · rintro ⟨i₀, hi₀, s, rfl, rfl⟩
    exact doubleBoxColoring_special hn heven m specTarget specColor i₀ hi₀ s

private lemma noncentral_incident_cases {v : {s : Finset (ZMod n) // s.card = 2}}
    (hv_nc : ∀ r : ZMod n, v ≠ pairSubtype (evenPair_ne heven r).symm)
    {e : (johnsonGraph (ZMod n) 2).edgeSet}
    (hve : v ∈ (e : Sym2 {s : Finset (ZMod n) // s.card = 2})) :
    (∃ (r : ZMod n) (f : (⊤ : SimpleGraph {x : ZMod n // x ≠ r}).edgeSet)
        (hf : ⟨evenPair heven r, evenPair_ne heven r⟩ ∉ (f : Sym2 {x : ZMod n // x ≠ r})),
        johnsonTwoEdgeEquiv (ZMod n) e = ⟨r, f⟩ ∧ r ∈ v.1 ∧
        doubleBoxColoring hn heven m specTarget specColor e =
          Sum.inl (r, (isKFactorization_evenBoxFactorization hn heven r).lineGraphColoring
            (fiberEdgeToBox hn heven r f hf))) ∨
    (∃ (i₀ : ZMod n) (hi₀ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀ = 0)
        (s : Bool),
        v = specialVert heven i₀ s (specTarget i₀ hi₀ s) ∧
        e = doubleBoxEdge heven i₀ s (specTarget i₀ hi₀ s) ∧
        doubleBoxColoring hn heven m specTarget specColor e = Sum.inr (specColor i₀ s)) ∨
    (∃ (r : ZMod n) (j₀ : {x : ZMod n // x ≠ r})
        (hj₀ : j₀ ≠ ⟨evenPair heven r, evenPair_ne heven r⟩) (k : Fin (n - 3)),
        v = pairSubtype j₀.2.symm ∧
        evenPair heven r ∉ v.1 ∧
        e = (johnsonTwoEdgeEquiv (ZMod n)).symm
          ⟨r, (⟨s(⟨evenPair heven r, evenPair_ne heven r⟩, j₀), (top_adj _ _).mpr hj₀.symm⟩ :
            (⊤ : SimpleGraph {x : ZMod n // x ≠ r}).edgeSet)⟩ ∧
        doubleBoxColoring hn heven m specTarget specColor e = Sum.inl (evenPair heven r, k)) := by
  set p := johnsonTwoEdgeEquiv (ZMod n) e
  set r := p.1
  set f := p.2
  have he_symm : e = (johnsonTwoEdgeEquiv (ZMod n)).symm ⟨r, f⟩ :=
    ((johnsonTwoEdgeEquiv (ZMod n)).symm_apply_apply e).symm
  obtain ⟨w, hw, hw_eq⟩ := (mem_edge_iff_johnsonTwoEdgeEquiv e v).mp hve
  change w ∈ (f : Sym2 {x : ZMod n // x ≠ r}) at hw
  change v.1 = {r, w.1} at hw_eq
  have hr_mem : r ∈ v.1 := by rw [hw_eq]; exact Finset.mem_insert_self _ _
  by_cases hf : ⟨evenPair heven r, evenPair_ne heven r⟩ ∈ (f : Sym2 {x : ZMod n // x ≠ r})
  · right
    have hw_ne_pr : w ≠ ⟨evenPair heven r, evenPair_ne heven r⟩ := by
      intro h
      apply hv_nc r
      apply Subtype.ext
      rw [hw_eq, pairSubtype_val, h, Finset.pair_comm]
    let j₀ := Sym2.Mem.other hf
    have hj₀_ne : j₀ ≠ ⟨evenPair heven r, evenPair_ne heven r⟩ := by
      intro h
      have hdiag := not_isDiag_of_mem_edgeSet _ f.2
      rw [← Sym2.other_spec hf, show Sym2.Mem.other hf = j₀ from rfl, h, Sym2.mk_isDiag_iff]
        at hdiag
      exact hdiag rfl
    have hw_eq_j₀ : w = j₀ := by
      have hf_eq : f.1 = s(⟨evenPair heven r, evenPair_ne heven r⟩, j₀) :=
        (Sym2.other_spec hf).symm
      rw [hf_eq, Sym2.mem_iff] at hw
      exact hw.elim (fun h ↦ absurd h hw_ne_pr) id
    have hv_eq_j₀ : v = pairSubtype j₀.2.symm := Subtype.ext <| by
      rw [pairSubtype_val, hw_eq, hw_eq_j₀]
    have hpr_notMem : evenPair heven r ∉ v.1 := by
      rw [hv_eq_j₀, pairSubtype_val, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨evenPair_ne heven r, fun h ↦ hj₀_ne (Subtype.ext h.symm)⟩
    have hj_box : j₀.1 ≠ evenCenter heven r ∧ j₀.1 ≠ evenPair heven (evenCenter heven r) :=
      (mem_boxVerts_evenCenter heven r j₀.1).mpr ⟨j₀.2, fun h ↦ hj₀_ne (Subtype.ext h)⟩
    let i₀ := evenCenter heven r
    let hi₀ := castHom_evenCenter heven r
    let s := decide (r ≠ i₀)
    have hr_if : r = if s then evenPair heven i₀ else i₀ :=
      doubleBox_evenCenter_self_if_side heven r
    let j : boxVerts heven i₀ := ⟨j₀.1, hj_box⟩
    let t := specTarget i₀ hi₀ s
    have hcol_db : doubleBoxColoring hn heven m specTarget specColor e =
        doubleBoxAssign hn heven m specTarget specColor i₀ hi₀ s (evenPair heven r) j.1 j.2 := by
      dsimp only [doubleBoxColoring, doubleBoxColoringAux]
      split_ifs with hmem
      · exact doubleBoxAssign_eq_of_eq hn heven m specTarget specColor _ _ rfl rfl rfl
      · exact absurd hf hmem
    by_cases hjt : j = t
    · left
      refine ⟨i₀, hi₀, s, ?_, ?_, ?_⟩
      · have hj_val : j₀.1 = t.1 := congrArg Subtype.val hjt
        apply Subtype.ext
        rw [hv_eq_j₀, pairSubtype_val, specialVert_val, hj_val, ← hr_if]
      · rw [he_symm, doubleBoxEdge_def]
        have hjt_val : j₀.1 = t.1 := congrArg Subtype.val hjt
        have hf_other : (f : Sym2 {x : ZMod n // x ≠ r}) =
            s(⟨evenPair heven r, evenPair_ne heven r⟩, j₀) :=
          (Sym2.other_spec hf).symm
        refine johnsonTwoEdgeEquiv_symm_eq_of_val hf_other
          (doubleBoxFiberEdge_val heven i₀ s t) ?_ ?_
        · exact (pairSubtype_evenPair_eq_iff heven r _).mpr (by rw [← hr_if])
        · apply Subtype.ext
          rw [pairSubtype_val, pairSubtype_val, hjt_val]
          change ({r, t.1} : Finset (ZMod n)) = {if s then evenPair heven i₀ else i₀, t.1}
          rw [hr_if]
      · rw [hcol_db]
        exact doubleBoxAssign_pos hn heven m specTarget specColor hi₀ hjt
    · right
      refine ⟨r, j₀, hj₀_ne, doubleBoxEquiv hn heven i₀ t ⟨j, hjt⟩, hv_eq_j₀, hpr_notMem, ?_, ?_⟩
      · rw [he_symm]
        congr 1
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        exact (Sym2.other_spec hf).symm
      · rw [hcol_db]
        exact doubleBoxAssign_neg hn heven m specTarget specColor hi₀ hjt
  · left
    refine ⟨r, f, hf, rfl, hr_mem, ?_⟩
    dsimp only [doubleBoxColoring]
    change doubleBoxColoringAux hn heven m specTarget specColor ⟨r, f⟩ = _
    exact doubleBoxColoringAux_of_notMem hn heven m specTarget specColor hf

/-- `doubleBoxColoring` is a proper edge-coloring whenever the two special edges of each
double-box receive distinct colors (`hspec_ne`) and each special color class is a matching at
noncentral vertices (`hmatch`). -/
theorem isProperEdgeColoring_doubleBoxColoring
    (hspec_ne : ∀ i₀, ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀ = 0 →
      specColor i₀ false ≠ specColor i₀ true)
    (hmatch : ∀ (i₁ : ZMod n) (hi₁ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₁ = 0)
      (s₁ : Bool) (i₂ : ZMod n)
      (hi₂ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₂ = 0) (s₂ : Bool),
      specColor i₁ s₁ = specColor i₂ s₂ →
      specialVert heven i₁ s₁ (specTarget i₁ hi₁ s₁) =
        specialVert heven i₂ s₂ (specTarget i₂ hi₂ s₂) →
      i₁ = i₂ ∧ s₁ = s₂) :
    (johnsonGraph (ZMod n) 2).IsProperEdgeColoring
      (doubleBoxColoring hn heven m specTarget specColor) := by
  intro e₁ e₂ hadj heq
  obtain ⟨hne, v, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.mp hadj
  by_cases hv_cent : ∃ r₀ : ZMod n, v = pairSubtype (evenPair_ne heven r₀).symm
  · obtain ⟨r₀, rfl⟩ := hv_cent
    let i₀ := evenCenter heven r₀
    have hi₀ := castHom_evenCenter heven r₀
    have hvr : pairSubtype (evenPair_ne heven r₀).symm =
        pairSubtype (evenPair_ne heven i₀).symm :=
      (pairSubtype_evenPair_eq_iff heven r₀ i₀).mpr
        (evenCenter_eq_self_of_castHom_eq_zero heven hi₀).symm
    rw [hvr] at hv₁ hv₂
    obtain ⟨s₁, j₁, he₁, hce₁⟩ :=
      doubleBoxEdge_of_incident_central hn heven m specTarget specColor hi₀ hv₁
    obtain ⟨s₂, j₂, he₂, hce₂⟩ :=
      doubleBoxEdge_of_incident_central hn heven m specTarget specColor hi₀ hv₂
    rw [hce₁, hce₂] at heq
    by_cases h1 : j₁ = specTarget i₀ hi₀ s₁ <;> by_cases h2 : j₂ = specTarget i₀ hi₀ s₂
    · rw [doubleBoxAssign_pos hn heven m specTarget specColor hi₀ h1,
        doubleBoxAssign_pos hn heven m specTarget specColor hi₀ h2] at heq
      have hs : s₁ = s₂ := by
        by_contra hs_ne
        cases s₁ <;> cases s₂
        · exact hs_ne rfl
        · exact hspec_ne i₀ hi₀ (Sum.inr.inj heq)
        · exact hspec_ne i₀ hi₀ (Sum.inr.inj heq).symm
        · exact hs_ne rfl
      subst hs
      rw [h1] at he₁
      rw [h2] at he₂
      exact hne (he₁.trans he₂.symm)
    · rw [doubleBoxAssign_pos hn heven m specTarget specColor hi₀ h1,
        doubleBoxAssign_neg hn heven m specTarget specColor hi₀ h2] at heq
      cases heq
    · rw [doubleBoxAssign_neg hn heven m specTarget specColor hi₀ h1,
        doubleBoxAssign_pos hn heven m specTarget specColor hi₀ h2] at heq
      cases heq
    · rw [doubleBoxAssign_neg hn heven m specTarget specColor hi₀ h1,
        doubleBoxAssign_neg hn heven m specTarget specColor hi₀ h2] at heq
      have hpeq := (Prod.ext_iff.mp (Sum.inl.inj heq)).1
      have hreq : (if s₁ then evenPair heven i₀ else i₀) =
          (if s₂ then evenPair heven i₀ else i₀) := evenPair_injective heven hpeq
      have hs : s₁ = s₂ := by
        cases s₁ <;> cases s₂
        · rfl
        · exact absurd hreq.symm (evenPair_ne heven i₀)
        · exact absurd hreq (evenPair_ne heven i₀)
        · rfl
      subst hs
      have hjeq := (Prod.ext_iff.mp (Sum.inl.inj heq)).2
      have hj' : (⟨j₁, h1⟩ : {x : boxVerts heven i₀ // x ≠ specTarget i₀ hi₀ s₁}) = ⟨j₂, h2⟩ :=
        (doubleBoxEquiv hn heven i₀ (specTarget i₀ hi₀ s₁)).injective hjeq
      have hj : j₁ = j₂ := congrArg Subtype.val hj'
      subst hj
      exact hne (he₁.trans he₂.symm)
  · push Not at hv_cent
    rcases noncentral_incident_cases hn heven m specTarget specColor hv_cent hv₁ with
      ⟨r₁, f₁, hf₁, hje₁, hr₁_mem, hc₁⟩ |
      ⟨i₁, hi₁, s₁, hv_eq₁, he₁_eq, hc₁⟩ |
      ⟨r₁, j₁, hj₁, k₁, hv_eq₁, hpr₁, he₁_eq, hc₁⟩ <;>
    rcases noncentral_incident_cases hn heven m specTarget specColor hv_cent hv₂ with
      ⟨r₂, f₂, hf₂, hje₂, hr₂_mem, hc₂⟩ |
      ⟨i₂, hi₂, s₂, hv_eq₂, he₂_eq, hc₂⟩ |
      ⟨r₂, j₂, hj₂, k₂, hv_eq₂, hpr₂, he₂_eq, hc₂⟩
    · have hr_eq : r₁ = r₂ := by
        rw [hc₁, hc₂] at heq; exact (Prod.ext_iff.mp (Sum.inl.inj heq)).1
      subst hr_eq
      have hadj_f := lineGraph_adj_of_johnsonTwoEdgeEquiv_fst_eq hadj hje₁ hje₂
      have hadj_b := lineGraph_adj_fiberEdgeToBox hn heven r₁ hf₁ hf₂ hadj_f
      have hcol_ne :=
        (isKFactorization_evenBoxFactorization hn heven r₁).lineGraphColoring.valid hadj_b
      rw [hc₁, hc₂] at heq
      exact hcol_ne (Prod.ext_iff.mp (Sum.inl.inj heq)).2
    · rw [hc₁, hc₂] at heq; cases heq
    · have hpr_eq : r₁ = evenPair heven r₂ := by
        rw [hc₁, hc₂] at heq; exact (Prod.ext_iff.mp (Sum.inl.inj heq)).1
      exact hpr₂ (hpr_eq ▸ hr₁_mem)
    · rw [hc₁, hc₂] at heq; cases heq
    · have hcol_eq : specColor i₁ s₁ = specColor i₂ s₂ := by
        rw [hc₁, hc₂] at heq; exact Sum.inr.inj heq
      obtain ⟨hi, hs⟩ := hmatch i₁ hi₁ s₁ i₂ hi₂ s₂ hcol_eq (hv_eq₁.symm.trans hv_eq₂)
      subst hi; subst hs; exact hne (he₁_eq.trans he₂_eq.symm)
    · rw [hc₁, hc₂] at heq; cases heq
    · have hpr_eq : evenPair heven r₁ = r₂ := by
        rw [hc₁, hc₂] at heq; exact (Prod.ext_iff.mp (Sum.inl.inj heq)).1
      exact hpr₁ (hpr_eq.symm ▸ hr₂_mem)
    · rw [hc₁, hc₂] at heq; cases heq
    · have hpr_eq : evenPair heven r₁ = evenPair heven r₂ := by
        rw [hc₁, hc₂] at heq; exact (Prod.ext_iff.mp (Sum.inl.inj heq)).1
      have hr_eq : r₁ = r₂ := evenPair_injective heven hpr_eq
      subst hr_eq
      have hj_eq : j₁ = j₂ :=
        Subtype.ext (pairSubtype_inj_right r₁ j₁.2.symm j₂.2.symm (hv_eq₁.symm.trans hv_eq₂))
      subst hj_eq; exact hne (he₁_eq.trans he₂_eq.symm)

private lemma doubleBox_box_special_adj
    (hmeet : ∀ (q : Fin m) (r : ZMod n),
      (∃ s : Bool, specColor (evenCenter heven r) s = q) ∨
      ∃ (i₀ : ZMod n) (hi₀ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀ = 0)
        (s : Bool), specColor i₀ s = q ∧ r = (specTarget i₀ hi₀ s).1)
    (r₁ : ZMod n) (k₁ : Fin (n - 3)) (q : Fin m) :
    ∃ e₁ e₂ : (johnsonGraph (ZMod n) 2).edgeSet,
      (johnsonGraph (ZMod n) 2).lineGraph.Adj e₁ e₂ ∧
      doubleBoxColoring hn heven m specTarget specColor e₁ = Sum.inl (r₁, k₁) ∧
      doubleBoxColoring hn heven m specTarget specColor e₂ = Sum.inr q := by
  let c := doubleBoxColoring hn heven m specTarget specColor
  rcases hmeet q r₁ with ⟨s, hs⟩ | ⟨i₀, hi₀, s, hs_col, hr_eq⟩
  · let i₀ := evenCenter heven r₁
    have hi₀ := castHom_evenCenter heven r₁
    let r' := evenPair heven r₁
    let s' := decide (r' ≠ i₀)
    have hr'_if := doubleBox_evenCenter_if_side heven r₁
    let t' := specTarget i₀ hi₀ s'
    let j' := ((doubleBoxEquiv hn heven i₀ t').symm k₁).1
    let e₁ := doubleBoxEdge heven i₀ s' j'
    let e₂ := doubleBoxEdge heven i₀ s (specTarget i₀ hi₀ s)
    have hce₁ : c e₁ = Sum.inl (r₁, k₁) := by
      dsimp only [c, e₁, j', t']
      rw [doubleBoxColoring_reused, ← hr'_if, evenPair_evenPair]
    have hce₂ : c e₂ = Sum.inr q := by
      dsimp only [c, e₂]; rw [doubleBoxColoring_special, hs]
    refine ⟨e₁, e₂, lineGraph_adj_iff_exists.mpr ⟨fun heq ↦ ?_,
      pairSubtype (evenPair_ne heven i₀).symm,
      mem_central_doubleBoxEdge heven i₀ s' j',
      mem_central_doubleBoxEdge heven i₀ s _⟩, hce₁, hce₂⟩
    have hcol := congrArg c heq
    rw [hce₁, hce₂] at hcol
    cases hcol
  · let r' := if s then evenPair heven i₀ else i₀
    let ts := specTarget i₀ hi₀ s
    have hr_ne_i₀ : r₁ ≠ i₀ ∧ r₁ ≠ evenPair heven i₀ := hr_eq ▸ ts.2
    have hr'_in_box : r' ≠ r₁ ∧ r' ≠ evenPair heven r₁ := by
      refine ⟨?_, ?_⟩
      · dsimp only [r']; cases s <;> [exact hr_ne_i₀.1.symm; exact hr_ne_i₀.2.symm]
      · intro h
        have h' : evenPair heven r' = r₁ := by rw [h, evenPair_evenPair]
        dsimp only [r'] at h'
        cases s
        · exact hr_ne_i₀.2 h'.symm
        · exact hr_ne_i₀.1 (by simpa [evenPair_evenPair] using h'.symm)
    let v₁ : boxVerts heven r₁ := ⟨r', hr'_in_box⟩
    obtain ⟨w₁, hw₁, hc₁⟩ := exists_edge_evenBoxFactorization hn heven r₁ v₁ k₁
    let b₁ : (⊤ : SimpleGraph (boxVerts heven r₁)).edgeSet := ⟨s(v₁, w₁), hw₁⟩
    let e₁ := (johnsonTwoEdgeEquiv (ZMod n)).symm ⟨r₁, boxEdgeToFiber heven r₁ b₁⟩
    let e₂ := doubleBoxEdge heven i₀ s ts
    have hce₁ : c e₁ = Sum.inl (r₁, k₁) := by
      dsimp only [c, e₁]; rw [doubleBoxColoring_box, hc₁]
    have hce₂ : c e₂ = Sum.inr q := by
      dsimp only [c, e₂, ts]; rw [doubleBoxColoring_special, hs_col]
    refine ⟨e₁, e₂, ?_, hce₁, hce₂⟩
    have hv_mem₁ : pairSubtype hr'_in_box.1.symm ∈
        (e₁ : Sym2 {s : Finset (ZMod n) // s.card = 2}) := by
      rw [mem_johnsonTwoEdgeEquiv_symm_iff, boxEdgeToFiber_val]
      exact ⟨boxToFiberEmb heven r₁ v₁, Sym2.mem_map.mpr ⟨v₁, Sym2.mem_mk_left _ _, rfl⟩,
        by rw [pairSubtype_val, boxToFiberEmb_coe]⟩
    have hv_mem₂ : pairSubtype hr'_in_box.1.symm ∈
        (e₂ : Sym2 {s : Finset (ZMod n) // s.card = 2}) := by
      have hts_eq := mem_box_doubleBoxEdge heven i₀ s ts
      have heq_sub : pairSubtype hr'_in_box.1.symm = specialVert heven i₀ s ts := by
        apply Subtype.ext
        rw [pairSubtype_val, specialVert_val, hr_eq, Finset.pair_comm]
      rw [heq_sub]
      exact hts_eq
    refine lineGraph_adj_iff_exists.mpr ⟨fun heq ↦ ?_, _, hv_mem₁, hv_mem₂⟩
    have hcol := congrArg c heq
    rw [hce₁, hce₂] at hcol
    cases hcol

/-- `doubleBoxColoring` is a complete proper edge-coloring of `johnsonGraph (ZMod n) 2` whenever
`hspec_ne`, `hmatch`, `hpair` (every pair of distinct special colors appears together at some
double-box), and `hmeet` (every special color meets every box either at its own double-box or via
a designated target endpoint) hold. -/
theorem isCompleteEdgeColoring_doubleBoxColoring (hm : 0 < m)
    (hspec_ne : ∀ i₀, ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀ = 0 →
      specColor i₀ false ≠ specColor i₀ true)
    (hmatch : ∀ (i₁ : ZMod n) (hi₁ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₁ = 0)
      (s₁ : Bool) (i₂ : ZMod n)
      (hi₂ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₂ = 0) (s₂ : Bool),
      specColor i₁ s₁ = specColor i₂ s₂ →
      specialVert heven i₁ s₁ (specTarget i₁ hi₁ s₁) =
        specialVert heven i₂ s₂ (specTarget i₂ hi₂ s₂) →
      i₁ = i₂ ∧ s₁ = s₂)
    (hpair : ∀ q₁ q₂ : Fin m, q₁ ≠ q₂ →
      ∃ (i₀ : ZMod n) (_ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀ = 0),
        (specColor i₀ false = q₁ ∧ specColor i₀ true = q₂) ∨
        (specColor i₀ false = q₂ ∧ specColor i₀ true = q₁))
    (hmeet : ∀ (q : Fin m) (r : ZMod n),
      (∃ s : Bool, specColor (evenCenter heven r) s = q) ∨
      ∃ (i₀ : ZMod n) (hi₀ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀ = 0)
        (s : Bool), specColor i₀ s = q ∧ r = (specTarget i₀ hi₀ s).1) :
    (johnsonGraph (ZMod n) 2).IsCompleteEdgeColoring
      (doubleBoxColoring hn heven m specTarget specColor) := by
  let c := doubleBoxColoring hn heven m specTarget specColor
  have hprop := isProperEdgeColoring_doubleBoxColoring hn heven m specTarget specColor hspec_ne
    hmatch
  have hcomp : ∀ ⦃a b : (ZMod n × Fin (n - 3)) ⊕ Fin m⦄, a ≠ b →
      ∃ e₁ e₂ : (johnsonGraph (ZMod n) 2).edgeSet,
        (johnsonGraph (ZMod n) 2).lineGraph.Adj e₁ e₂ ∧ c e₁ = a ∧ c e₂ = b := by
    rintro (⟨r₁, k₁⟩ | q₁) (⟨r₂, k₂⟩ | q₂) hab
    · by_cases hr₁₂ : r₁ = r₂
      · subst hr₁₂
        have hk₁₂ : k₁ ≠ k₂ := fun h ↦ hab (by rw [h])
        let v : boxVerts heven r₁ := boxVertsDefault hn heven r₁
        obtain ⟨w₁, hw₁, hc₁⟩ := exists_edge_evenBoxFactorization hn heven r₁ v k₁
        obtain ⟨w₂, hw₂, hc₂⟩ := exists_edge_evenBoxFactorization hn heven r₁ v k₂
        let b₁ : (⊤ : SimpleGraph (boxVerts heven r₁)).edgeSet := ⟨s(v, w₁), hw₁⟩
        let b₂ : (⊤ : SimpleGraph (boxVerts heven r₁)).edgeSet := ⟨s(v, w₂), hw₂⟩
        let e₁ := (johnsonTwoEdgeEquiv (ZMod n)).symm ⟨r₁, boxEdgeToFiber heven r₁ b₁⟩
        let e₂ := (johnsonTwoEdgeEquiv (ZMod n)).symm ⟨r₁, boxEdgeToFiber heven r₁ b₂⟩
        have hce₁ : c e₁ = Sum.inl (r₁, k₁) := by
          dsimp only [c, e₁]; rw [doubleBoxColoring_box, hc₁]
        have hce₂ : c e₂ = Sum.inl (r₁, k₂) := by
          dsimp only [c, e₂]; rw [doubleBoxColoring_box, hc₂]
        refine ⟨e₁, e₂, ?_, hce₁, hce₂⟩
        rw [johnsonTwoEdgeEquiv_symm_lineGraph_adj_iff]
        refine lineGraph_adj_iff_exists.mpr ⟨fun heq ↦ hk₁₂ ?_, boxToFiberEmb heven r₁ v,
          by rw [boxEdgeToFiber_val]; exact Sym2.mem_map.mpr ⟨v, Sym2.mem_mk_left _ _, rfl⟩,
          by rw [boxEdgeToFiber_val]; exact Sym2.mem_map.mpr ⟨v, Sym2.mem_mk_left _ _, rfl⟩⟩
        have hfb : b₁ = b₂ := by
          rw [← fiberEdgeToBox_boxEdgeToFiber hn heven r₁ b₁,
            ← fiberEdgeToBox_boxEdgeToFiber hn heven r₁ b₂]
          simp_rw [heq]
        dsimp only [b₁, b₂] at hfb
        rw [← hc₁, ← hc₂,
          congrArg (isKFactorization_evenBoxFactorization hn heven r₁).lineGraphColoring hfb]
      · by_cases hp₁₂ : r₂ = evenPair heven r₁
        · subst hp₁₂
          let i₀ := evenCenter heven r₁
          have hi₀ := castHom_evenCenter heven r₁
          let s₁ := decide (r₁ ≠ i₀)
          let s₂ := decide (evenPair heven r₁ ≠ i₀)
          have hr₁_if : r₁ = if s₁ then evenPair heven i₀ else i₀ :=
            doubleBox_evenCenter_self_if_side heven r₁
          have hr₂_if := doubleBox_evenCenter_if_side heven r₁
          let e₁ := doubleBoxEdge heven i₀ s₂
            ((doubleBoxEquiv hn heven i₀ (specTarget i₀ hi₀ s₂)).symm k₁).1
          let e₂ := doubleBoxEdge heven i₀ s₁
            ((doubleBoxEquiv hn heven i₀ (specTarget i₀ hi₀ s₁)).symm k₂).1
          have hce₁ : c e₁ = Sum.inl (r₁, k₁) := by
            dsimp only [c, e₁]; rw [doubleBoxColoring_reused, ← hr₂_if, evenPair_evenPair]
          have hce₂ : c e₂ = Sum.inl (evenPair heven r₁, k₂) := by
            dsimp only [c, e₂]; rw [doubleBoxColoring_reused, ← hr₁_if]
          refine ⟨e₁, e₂, lineGraph_adj_iff_exists.mpr ⟨fun heq ↦ hab ?_,
            pairSubtype (evenPair_ne heven i₀).symm,
            mem_central_doubleBoxEdge heven i₀ s₂ _,
            mem_central_doubleBoxEdge heven i₀ s₁ _⟩, hce₁, hce₂⟩
          rw [← hce₁, ← hce₂, heq]
        · have hr₂₁ : r₁ ≠ r₂ ∧ r₁ ≠ evenPair heven r₂ :=
            ⟨hr₁₂, fun h ↦ hp₁₂ (by rw [h, evenPair_evenPair])⟩
          have hr₁₂' : r₂ ≠ r₁ ∧ r₂ ≠ evenPair heven r₁ := ⟨Ne.symm hr₁₂, hp₁₂⟩
          let v₁ : boxVerts heven r₁ := ⟨r₂, hr₁₂'⟩
          let v₂ : boxVerts heven r₂ := ⟨r₁, hr₂₁⟩
          obtain ⟨w₁, hw₁, hc₁⟩ := exists_edge_evenBoxFactorization hn heven r₁ v₁ k₁
          obtain ⟨w₂, hw₂, hc₂⟩ := exists_edge_evenBoxFactorization hn heven r₂ v₂ k₂
          let b₁ : (⊤ : SimpleGraph (boxVerts heven r₁)).edgeSet := ⟨s(v₁, w₁), hw₁⟩
          let b₂ : (⊤ : SimpleGraph (boxVerts heven r₂)).edgeSet := ⟨s(v₂, w₂), hw₂⟩
          let e₁ := (johnsonTwoEdgeEquiv (ZMod n)).symm ⟨r₁, boxEdgeToFiber heven r₁ b₁⟩
          let e₂ := (johnsonTwoEdgeEquiv (ZMod n)).symm ⟨r₂, boxEdgeToFiber heven r₂ b₂⟩
          refine ⟨e₁, e₂, ?_,
            by dsimp only [c, e₁]; rw [doubleBoxColoring_box, hc₁],
            by dsimp only [c, e₂]; rw [doubleBoxColoring_box, hc₂]⟩
          refine johnsonTwoEdgeEquiv_symm_lineGraph_adj_of_ne hr₁₂ ?_ ?_
          · rw [boxEdgeToFiber_val]
            exact Sym2.mem_map.mpr ⟨v₁, Sym2.mem_mk_left _ _, Subtype.ext (boxToFiberEmb_coe ..)⟩
          · rw [boxEdgeToFiber_val]
            exact Sym2.mem_map.mpr ⟨v₂, Sym2.mem_mk_left _ _, Subtype.ext (boxToFiberEmb_coe ..)⟩
    · exact doubleBox_box_special_adj hn heven m specTarget specColor hmeet r₁ k₁ q₂
    · obtain ⟨e₁, e₂, hadj, hce₁, hce₂⟩ :=
        doubleBox_box_special_adj hn heven m specTarget specColor hmeet r₂ k₂ q₁
      exact ⟨e₂, e₁, hadj.symm, hce₂, hce₁⟩
    · have hne : q₁ ≠ q₂ := fun h ↦ hab (by rw [h])
      obtain ⟨i₀, hi₀, hcases⟩ := hpair q₁ q₂ hne
      let ef := doubleBoxEdge heven i₀ false (specTarget i₀ hi₀ false)
      let et := doubleBoxEdge heven i₀ true (specTarget i₀ hi₀ true)
      have hcf : c ef = Sum.inr (specColor i₀ false) :=
        doubleBoxColoring_special hn heven m specTarget specColor i₀ hi₀ false
      have hct : c et = Sum.inr (specColor i₀ true) :=
        doubleBoxColoring_special hn heven m specTarget specColor i₀ hi₀ true
      have hadj_ft : (johnsonGraph (ZMod n) 2).lineGraph.Adj ef et := by
        refine lineGraph_adj_iff_exists.mpr ⟨fun heq ↦ ?_,
          pairSubtype (evenPair_ne heven i₀).symm,
          mem_central_doubleBoxEdge heven i₀ false _,
          mem_central_doubleBoxEdge heven i₀ true _⟩
        have hcol := congrArg c heq
        rw [hcf, hct] at hcol
        exact hspec_ne i₀ hi₀ (Sum.inr.inj hcol)
      rcases hcases with ⟨hf1, ht2⟩ | ⟨hf2, ht1⟩
      · exact ⟨ef, et, hadj_ft, hcf.trans (congrArg Sum.inr hf1), hct.trans (congrArg Sum.inr ht2)⟩
      · exact ⟨et, ef, hadj_ft.symm, hct.trans (congrArg Sum.inr ht1),
          hcf.trans (congrArg Sum.inr hf2)⟩
  have hsurj : Function.Surjective c := by
    intro a
    have hne_pal : ∃ b : (ZMod n × Fin (n - 3)) ⊕ Fin m, a ≠ b := by
      rcases a with ⟨r, k⟩ | q
      · exact ⟨Sum.inr ⟨0, hm⟩, Sum.inl_ne_inr⟩
      · exact ⟨Sum.inl (0, ⟨0, by omega⟩), Sum.inr_ne_inl⟩
    obtain ⟨b, hab⟩ := hne_pal
    obtain ⟨e₁, _, _, hce₁, _⟩ := hcomp hab
    exact ⟨e₁, hce₁⟩
  exact ⟨hprop, hsurj, hcomp⟩

end WithSpec

/-- Transfers a complete proper `((ZMod n × Fin (n - 3)) ⊕ Fin m)`-edge-coloring of
`johnsonGraph (ZMod n) 2` to `(johnsonGraph (Fin n) 2).IsCompletelyEdgeColorable (n * (n - 3) + m)`
via `ZMod.finEquiv n`. -/
theorem isCompletelyEdgeColorable_johnsonGraph_fin_of_zmod {n m : ℕ} [NeZero n]
    {c : (johnsonGraph (ZMod n) 2).EdgeLabeling ((ZMod n × Fin (n - 3)) ⊕ Fin m)}
    (hc : (johnsonGraph (ZMod n) 2).IsCompleteEdgeColoring c) :
    (johnsonGraph (Fin n) 2).IsCompletelyEdgeColorable (n * (n - 3) + m) := by
  have hcard : Fintype.card ((ZMod n × Fin (n - 3)) ⊕ Fin m) = n * (n - 3) + m := by
    simp [ZMod.card]
  let eCol : ((ZMod n × Fin (n - 3)) ⊕ Fin m) ≃ Fin (n * (n - 3) + m) :=
    Fintype.equivFinOfCardEq hcard
  have hc' : (johnsonGraph (ZMod n) 2).IsCompleteEdgeColoring (c.compRight eCol) := by
    refine ⟨hc.1.compRight_of_injective eCol.injective, eCol.surjective.comp hc.2.1,
      fun a b hab ↦ ?_⟩
    obtain ⟨e₁, e₂, hadj, h₁, h₂⟩ := hc.2.2 (eCol.symm.injective.ne hab)
    exact ⟨e₁, e₂, hadj, by simp [h₁], by simp [h₂]⟩
  have hzmod : (johnsonGraph (ZMod n) 2).IsCompletelyEdgeColorable (n * (n - 3) + m) :=
    ⟨c.compRight eCol, hc'⟩
  have hiso : johnsonGraph (Fin n) 2 ≃g johnsonGraph (ZMod n) 2 :=
    johnsonGraphIso (ZMod.finEquiv n).toEquiv 2
  exact (isCompletelyEdgeColorable_iff_lineGraph _ _).mpr
    ((hiso.lineGraph.completeColorable_iff _).mpr
      ((isCompletelyEdgeColorable_iff_lineGraph _ _).mp hzmod))

end DoubleBoxConstruction

end Papers.arxiv_2608_05056
