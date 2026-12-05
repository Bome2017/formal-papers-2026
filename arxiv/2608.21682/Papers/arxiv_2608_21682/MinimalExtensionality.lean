module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daheng Ju, "A new kind of anti-foundation
   axioms", arXiv:2608.21682 (v1), https://arxiv.org/abs/2608.21682v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21682.ChainFamily
public import Papers.arxiv_2608_21682.MaximalRelations

/-!
# Minimal Extensionality, $\sim_{\mathrm{M}}'$, and Partial Directions of Theorem 11

This module formalizes the Mostowski collapse lemma, Classes 1–3, $\sim_{\mathrm{M}}'$,
the set property for $\sim_{\mathrm{M}}'$, and implications `(III) → (II)` and `(I) → (III)`
of Theorem 11 from Section 5 of Daheng Ju, *A new kind of anti-foundation axioms*
(`arXiv:2608.21682`, `main.tex:574–602`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Infinite paths, well-founded / quasi-well-founded APGs, and Mostowski Collapse**:
   `IsInfGraphPath`, `IsWFGraph`, `IsQuasiWFGraph`, `isGraphExt_descSubgraph`,
   `isGraphIso_of_isGraphExt_of_isQuasiWFGraph`,
   `isGraphIso_qNat_one_of_isQuasiWFGraph_of_hasParent`.
2. **$\sim_{\mathrm{M}}'$ and Classes 1–3**: `HasDescGEmpty`, `HasDescQ1`, `InClass1`, `InClass2`,
   `InClass3`, `simMaxPrimeRel`, `simMaxPrimeRelB`, `UniformFODef.simMaxPrimeRel`, pairwise
   disjointness, closure under `IsGraphIso`/`starIso`, and `isRegularGraphRel_simMaxPrimeRel`.
3. **Partial directions of Theorem 11**: `hasSetProperty_simMaxPrimeRel`,
   `le_simMaxRel_of_hasSetProperty`, `simMaxPrimeRel_le_simMaxRel`,
   `isGraphExt_and_isQuasiWFGraph_of_isGraphSimExt_simMaxPrimeRel` (`(III) → (II)`), and
   `isGraphSimExt_simMaxPrimeRel_of_simMaxRel` (`(I) → (III)`). The remaining `(II) → (I)`
   implication, `thm11_tfae`, and Corollary 7 live in `Papers.arxiv_2608_21682.Theorem11`.

## Source correspondence & errata

* `main.tex` (`arXiv:2608.21682`): Section 5 (`574–610`).
* Errata: None.
-/

public section

universe u

namespace Papers.arxiv_2608_21682

open FirstOrder FirstOrder.Language

/-! ### 1. Infinite Paths, Well-Founded & Quasi-Well-Founded APGs, and Syntactic Formulas -/

section PathAndWFDefs

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- An infinite directed path `f : ω → V_g` in the pointed graph `g`. -/
def IsInfGraphPath (g f : V) : Prop :=
  IsMapInto hV f (omegaSet hV) (graphVert hV g) ∧ ∀ n : V, n ∈ₛ omegaSet hV →
    kuratowskiPair hV (fnApp hV f n) (fnApp hV f (succSet hV n)) ∈ₛ graphEdge hV g

@[simp] theorem isInfGraphPath_iff {g f : V} : IsInfGraphPath hV g f ↔
    IsMapInto hV f (omegaSet hV) (graphVert hV g) ∧ ∀ n : V, n ∈ₛ omegaSet hV →
      kuratowskiPair hV (fnApp hV f n) (fnApp hV f (succSet hV n)) ∈ₛ graphEdge hV g :=
  Iff.rfl

/-- An APG `g` is *well-founded* if it admits no infinite directed path (`main.tex:580`). -/
def IsWFGraph (g : V) : Prop := IsAPG hV g ∧ ¬ ∃ f : V, IsInfGraphPath hV g f

theorem isWFGraph_iff {g : V} :
    IsWFGraph hV g ↔ IsAPG hV g ∧ ¬ ∃ f : V, IsInfGraphPath hV g f := Iff.rfl

/-- An APG `g` is *quasi-well-founded* (`main.tex:580`) if it is well-founded, or it contains a
unique vertex `a` with `g[a] ≅ Q_1` and every infinite path in `g` eventually stays at `a`. -/
def IsQuasiWFGraph (g : V) : Prop :=
  IsWFGraph hV g ∨
    (IsAPG hV g ∧
      (∃! a : V, a ∈ₛ graphVert hV g ∧ IsGraphIso hV (descSubgraph hV g a) (qNat hV 1)) ∧
      ∀ a : V, a ∈ₛ graphVert hV g → IsGraphIso hV (descSubgraph hV g a) (qNat hV 1) →
        ∀ f : V, IsInfGraphPath hV g f → ∃ N : V, N ∈ₛ omegaSet hV ∧
          ∀ n : V, n ∈ₛ omegaSet hV → (N ∈ₛ n ∨ N = n) → fnApp hV f n = a)

theorem isQuasiWFGraph_iff {g : V} : IsQuasiWFGraph hV g ↔ IsWFGraph hV g ∨
    (IsAPG hV g ∧
      (∃! a : V, a ∈ₛ graphVert hV g ∧ IsGraphIso hV (descSubgraph hV g a) (qNat hV 1)) ∧
      ∀ a : V, a ∈ₛ graphVert hV g → IsGraphIso hV (descSubgraph hV g a) (qNat hV 1) →
        ∀ f : V, IsInfGraphPath hV g f → ∃ N : V, N ∈ₛ omegaSet hV ∧
          ∀ n : V, n ∈ₛ omegaSet hV → (N ∈ₛ n ∨ N = n) → fnApp hV f n = a) := Iff.rfl

theorem IsWFGraph.isAPG {hV : V ⊨ zfcMinusTheory} {g : V} (h : IsWFGraph hV g) :
    IsAPG hV g := h.1

theorem IsQuasiWFGraph.isAPG {hV : V ⊨ zfcMinusTheory} {g : V} (h : IsQuasiWFGraph hV g) :
    IsAPG hV g := h.elim (·.1) (·.1)

theorem IsWFGraph.isQuasiWFGraph {hV : V ⊨ zfcMinusTheory} {g : V} (h : IsWFGraph hV g) :
    IsQuasiWFGraph hV g := Or.inl h

end PathAndWFDefs

section PathAndWFProps

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

theorem mem_cartProd_sep {n : ℕ} {Q : (Fin (n + 1) → V) → Prop} (hQ : FODefOn V Q)
    {ps : Fin n → V} {a b u v : V} :
    kuratowskiPair hV u v ∈ₛ FODefOn.sepSet hV hQ ps (cartProd hV a b) ↔
      u ∈ₛ a ∧ v ∈ₛ b ∧ Q (Fin.snoc ps (kuratowskiPair hV u v)) := by
  rw [FODefOn.setMem_sepSet_iff, setMem_cartProd_iff]
  refine ⟨fun ⟨⟨_, _, hu, hv, e⟩, hp⟩ ↦ ?_, fun ⟨hu, hv, hp⟩ ↦ ⟨⟨u, v, hu, hv, rfl⟩, hp⟩⟩
  obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp e; exact ⟨hu, hv, hp⟩

theorem exists_omegaSeq_of_FODef {n : ℕ} {P : (Fin (n + 2) → V) → Prop}
    (hP : FODefOn V P) (ps : Fin n → V) (b : V)
    (huniq : ∀ k : V, k ∈ₛ omegaSet hV → ∃ y : V, y ∈ₛ b ∧ P (Fin.snoc (Fin.snoc ps k) y) ∧
        ∀ y' : V, P (Fin.snoc (Fin.snoc ps k) y') → y' = y) :
    ∃ f : V, IsMapInto hV f (omegaSet hV) b ∧
      ∀ k : V, k ∈ₛ omegaSet hV → P (Fin.snoc (Fin.snoc ps k) (fnApp hV f k)) := by
  let idx : Fin (n + 2) → Fin (n + 3) :=
    Fin.snoc (Fin.snoc (fun i : Fin n ↦ i.castSucc.castSucc.castSucc)
      (Fin.last (n + 1)).castSucc) (Fin.last (n + 2))
  have hidx : ∀ (xs : Fin (n + 1) → V) (k y : V),
      Fin.snoc (Fin.snoc xs k) y ∘ idx = Fin.snoc (Fin.snoc (Fin.init xs) k) y := fun xs k y ↦
    funext <| Fin.lastCases (by simp [idx])
      (Fin.lastCases (by simp [idx]) fun i ↦ by simp [idx, Fin.init])
  have hQ : FODefOn V (fun xs : Fin (n + 1) → V ↦ ∃ k y : V, xs (Fin.last n) =
      kuratowskiPair hV k y ∧ P (Fin.snoc (Fin.snoc (Fin.init xs) k) y)) :=
    ((FODefOn.eq_kuratowskiPair hV (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc
      (Fin.last (n + 2))).and (hP.relabel idx)).ex.ex.congr fun xs ↦ exists₂_congr fun k y ↦ by
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hidx]
  let f := FODefOn.sepSet hV hQ ps (cartProd hV (omegaSet hV) b)
  have hf_mem : ∀ k y : V, kuratowskiPair hV k y ∈ₛ f ↔
      k ∈ₛ omegaSet hV ∧ y ∈ₛ b ∧ P (Fin.snoc (Fin.snoc ps k) y) := fun k y ↦ by
    dsimp only [f]; rw [mem_cartProd_sep]; simp only [Fin.snoc_last, Fin.init_snoc]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun ⟨_, _, e, hp⟩ ↦ by obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp e; exact hp,
       fun hp ↦ ⟨k, y, rfl, hp⟩⟩
  have hf_map : IsMapInto hV f (omegaSet hV) b := (isMapInto_iff hV).mpr
    ⟨fun _ hp ↦ (setMem_cartProd_iff hV).mp ((FODefOn.setMem_sepSet_iff (hV := hV)).mp hp).1,
     fun k hk ↦ let ⟨y, hyb, hyP, hyu⟩ := huniq k hk
       ⟨y, (hf_mem k y).mpr ⟨hk, hyb, hyP⟩, fun y' hy' ↦ hyu y' ((hf_mem k y').mp hy').2.2⟩⟩
  exact ⟨f, hf_map, fun k hk ↦
    ((hf_mem k (fnApp hV f k)).mp (fnApp_mem_of_isMapInto hV hf_map hk).1).2.2⟩

private lemma isInfGraphPath_succ_ne_point {g f n : V}
    (hpp : HasParentlessPoint hV g) (hf : IsInfGraphPath hV g f) (hn : n ∈ₛ omegaSet hV) :
    fnApp hV f (succSet hV n) ≠ graphPoint hV g := fun heq ↦
  (hasParentlessPoint_iff hV).mp hpp ⟨fnApp hV f n,
    (fnApp_mem_of_isMapInto hV hf.1 hn).2, heq ▸ hf.2 n hn⟩

private lemma isInfGraphPath_of_descSubgraph {g a f : V}
    (hf : IsInfGraphPath hV (descSubgraph hV g a) f) : IsInfGraphPath hV g f :=
  ⟨(isMapInto_iff hV).mpr ⟨fun _ hp ↦ let ⟨k, y, hk, hy, e⟩ := ((isMapInto_iff hV).mp hf.1).1 _ hp
      ⟨k, y, hk, ((setMem_graphVert_descSubgraph_iff hV).mp hy).1, e⟩,
    ((isMapInto_iff hV).mp hf.1).2⟩,
   fun n hn ↦ ((kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mp (hf.2 n hn)).1⟩

private lemma isInfGraphPath_shift_descSubgraph {g f : V} (hg : IsDirectedGraph hV g)
    (hpp : HasParentlessPoint hV g) (hf : IsInfGraphPath hV g f) :
    let v₁ := fnApp hV f (succSet hV (emptySet hV))
    v₁ ∈ₛ graphVert hV g ∧ v₁ ≠ graphPoint hV g ∧
      ∃ f' : V, IsInfGraphPath hV (descSubgraph hV g v₁) f' ∧
        ∀ n : V, n ∈ₛ omegaSet hV → fnApp hV f' n = fnApp hV f (succSet hV n) := by
  intro v₁; have h1ω := succSet_mem_omegaSet hV (emptySet_mem_omegaSet hV)
  have hv₁_v := (fnApp_mem_of_isMapInto hV hf.1 h1ω).2
  have hP : FODefOn V (fun xs : Fin 3 → V ↦ ∃ y s : V,
      s = succSet hV (xs 2) ∧ kuratowskiPair hV s y ∈ₛ xs 0 ∧ y ∈ₛ xs 1) :=
    ((FODefOn.eq_succSet hV 4 2).and
      ((FODefOn.mem_kuratowskiPair hV 0 4 3).and (FODefOn.of_mem 3 1))).ex.ex
  have hind := omegaSet_induction hV hP ![f, graphVert hV (descSubgraph hV g v₁)]
    ⟨v₁, succSet hV (emptySet hV), rfl, (fnApp_mem_of_isMapInto hV hf.1 h1ω).1,
      (setMem_graphVert_descSubgraph_iff hV).mpr ⟨hv₁_v, reachableInGraph_self hV hv₁_v⟩⟩
    fun k hk ⟨y, s, hs, hmem, hy⟩ ↦ by
      have hs' : s = succSet hV k := hs; subst hs'
      have hy' : y = fnApp hV f (succSet hV k) :=
        (fnApp_eq_of_mem hV (isMapInto_isFn hV hf.1) hmem).symm; subst hy'
      have hsk := succSet_mem_omegaSet hV hk; have hssk := succSet_mem_omegaSet hV hsk
      have hv := (fnApp_mem_of_isMapInto hV hf.1 hssk).2
      exact ⟨_, _, rfl, (fnApp_mem_of_isMapInto hV hf.1 hssk).1,
        (setMem_graphVert_descSubgraph_iff hV).mpr ⟨hv, reachableInGraph_step hV
          ((setMem_graphVert_descSubgraph_iff hV).mp hy).2 hv (hf.2 _ hsk)⟩⟩
  have hf_sub : ∀ n : V, n ∈ₛ omegaSet hV →
      fnApp hV f (succSet hV n) ∈ₛ graphVert hV (descSubgraph hV g v₁) := fun n hn ↦ by
    obtain ⟨_, s, hs, hm, hy⟩ := hind n hn; have hs' : s = succSet hV n := hs; subst hs'
    rwa [fnApp_eq_of_mem hV (isMapInto_isFn hV hf.1) hm]
  have hPf : FODefOn V (fun xs : Fin 3 → V ↦
      ∃ s : V, s = succSet hV (xs 1) ∧ kuratowskiPair hV s (xs 2) ∈ₛ xs 0) :=
    ((FODefOn.eq_succSet hV 3 1).and (FODefOn.mem_kuratowskiPair hV 0 3 2)).ex
  obtain ⟨f', hf'_map, hf'_p⟩ := exists_omegaSeq_of_FODef hV hPf ![f]
    (graphVert hV (descSubgraph hV g v₁)) fun k hk ↦ ⟨_, hf_sub k hk,
      ⟨succSet hV k, rfl, (fnApp_mem_of_isMapInto hV hf.1 (succSet_mem_omegaSet hV hk)).1⟩,
      fun y' ⟨s, hs, hm⟩ ↦ (fnApp_eq_of_mem hV (isMapInto_isFn hV hf.1)
        ((hs : s = succSet hV k) ▸ hm)).symm⟩
  have hf'_app : ∀ n : V, n ∈ₛ omegaSet hV → fnApp hV f' n = fnApp hV f (succSet hV n) :=
    fun n hn ↦ let ⟨s, hs, hm⟩ := hf'_p n hn
      (fnApp_eq_of_mem hV (isMapInto_isFn hV hf.1) ((hs : s = succSet hV n) ▸ hm)).symm
  refine ⟨hv₁_v, isInfGraphPath_succ_ne_point hV hpp hf (emptySet_mem_omegaSet hV),
    f', ⟨hf'_map, fun n hn ↦ ?_⟩, hf'_app⟩
  rw [hf'_app n hn, hf'_app _ (succSet_mem_omegaSet hV hn)]
  exact descSubgraph_edge_mem_of_src hV hg (hf_sub n hn) (hf.2 _ (succSet_mem_omegaSet hV hn))

private lemma isInfGraphPath_compFn_of_isGraphIsoFun {φ g g' f : V}
    (hφ : IsGraphIsoFun hV φ g g') (hf : IsInfGraphPath hV g f) :
    IsInfGraphPath hV g' (compFn hV φ f (omegaSet hV)) := by
  refine ⟨compFn_isMapInto hV hf.1 hφ.1.isMapInto, fun n hn ↦ ?_⟩
  have hsn := succSet_mem_omegaSet hV hn
  rw [fnApp_compFn hV hf.1 hφ.1.isMapInto hn, fnApp_compFn hV hf.1 hφ.1.isMapInto hsn]
  exact (hφ.2.2 _ _ (fnApp_mem_of_isMapInto hV hf.1 hn).2
    (fnApp_mem_of_isMapInto hV hf.1 hsn).2).mp (hf.2 n hn)

theorem isWFGraph_descSubgraph {g a : V} (hg : IsWFGraph hV g) (ha : a ∈ₛ graphVert hV g) :
    IsWFGraph hV (descSubgraph hV g a) :=
  ⟨isAPG_descSubgraph hV hg.1.isDirectedGraph ha, fun ⟨_, hf⟩ ↦
    hg.2 ⟨_, isInfGraphPath_of_descSubgraph hV hf⟩⟩

theorem isWFGraph_iff_of_isGraphIso {g g' : V} (hiso : IsGraphIso hV g g') :
    IsWFGraph hV g ↔ IsWFGraph hV g' :=
  let ⟨hg, hg', _, hφ⟩ := hiso
  ⟨fun hwf ↦ ⟨hg', fun ⟨_, hf'⟩ ↦ hwf.2 ⟨_, isInfGraphPath_compFn_of_isGraphIsoFun hV
      (isGraphIsoFun_inv hV hg.point_mem hφ) hf'⟩⟩,
   fun hwf ↦ ⟨hg, fun ⟨_, hf⟩ ↦ hwf.2 ⟨_, isInfGraphPath_compFn_of_isGraphIsoFun hV hφ hf⟩⟩⟩

theorem isQuasiWFGraph_descSubgraph {g a : V} (hq : IsQuasiWFGraph hV g)
    (ha : a ∈ₛ graphVert hV g) : IsQuasiWFGraph hV (descSubgraph hV g a) := by
  rcases hq with hwf | ⟨hg, ⟨q, ⟨hq_v, hq_iso⟩, hq_uniq⟩, hstab⟩
  · exact (isWFGraph_descSubgraph hV hwf ha).isQuasiWFGraph
  · have hga := isAPG_descSubgraph hV hg.isDirectedGraph ha
    by_cases hq_in : q ∈ₛ graphVert hV (descSubgraph hV g a)
    · refine Or.inr ⟨hga, ⟨q, ⟨hq_in, by rwa [descSubgraph_descSubgraph hV hg.isDirectedGraph ha
          hq_in]⟩, fun b ⟨hb, hbi⟩ ↦ hq_uniq b ⟨((setMem_graphVert_descSubgraph_iff hV).mp hb).1,
            descSubgraph_descSubgraph hV hg.isDirectedGraph ha hb ▸ hbi⟩⟩,
        fun b hb hbi f hf ↦ hstab b ((setMem_graphVert_descSubgraph_iff hV).mp hb).1
          (descSubgraph_descSubgraph hV hg.isDirectedGraph ha hb ▸ hbi) f
          (isInfGraphPath_of_descSubgraph hV hf)⟩
    · refine Or.inl ⟨hga, fun ⟨f, hf⟩ ↦ ?_⟩
      obtain ⟨N, hN, hN_eq⟩ := hstab q hq_v hq_iso f (isInfGraphPath_of_descSubgraph hV hf)
      exact hq_in ((hN_eq N hN (Or.inr rfl)) ▸ (fnApp_mem_of_isMapInto hV hf.1 hN).2)

theorem isQuasiWFGraph_iff_of_isGraphIso {g g' : V} (hiso : IsGraphIso hV g g') :
    IsQuasiWFGraph hV g ↔ IsQuasiWFGraph hV g' := by
  suffices h : ∀ {x y : V}, IsGraphIso hV x y → IsQuasiWFGraph hV x → IsQuasiWFGraph hV y from
    ⟨h hiso, h (isGraphIso_symm hV hiso)⟩
  rintro x y ⟨hx, hy, φ, hφ⟩ (hwf | ⟨_, ⟨a, ⟨ha_v, ha_iso⟩, ha_uniq⟩, hstab⟩)
  · exact ((isWFGraph_iff_of_isGraphIso hV ⟨hx, hy, φ, hφ⟩).mp hwf).isQuasiWFGraph
  · let ψ := invFn hV φ (graphVert hV x) (graphVert hV y)
    have hψ := isGraphIsoFun_inv hV hx.point_mem hφ
    have iso_back : ∀ b' : V, b' ∈ₛ graphVert hV y →
        IsGraphIso hV (descSubgraph hV y b') (qNat hV 1) → fnApp hV ψ b' ∈ₛ graphVert hV x ∧
          IsGraphIso hV (descSubgraph hV x (fnApp hV ψ b')) (qNat hV 1) := fun b' hb' hbi ↦
      ⟨(fnApp_mem_of_isMapInto hV hψ.1.isMapInto hb').2,
        isGraphIso_trans hV (isGraphIso_symm hV (isGraphIso_descSubgraph hV hy hx hψ hb')) hbi⟩
    refine Or.inr ⟨hy, ⟨fnApp hV φ a, ⟨(fnApp_mem_of_isMapInto hV hφ.1.isMapInto ha_v).2,
        isGraphIso_trans hV (isGraphIso_symm hV (isGraphIso_descSubgraph hV hx hy hφ ha_v)) ha_iso⟩,
      fun b' ⟨hb', hbi⟩ ↦ by rw [← fnApp_invFn_right hV hφ.1 hb', ha_uniq _ (iso_back b' hb' hbi)]⟩,
      fun b' hb' hbi f' hf' ↦ ?_⟩
    obtain ⟨hb_v, hb_iso⟩ := iso_back b' hb' hbi
    obtain ⟨N, hN, hN_eq⟩ := hstab _ hb_v hb_iso (compFn hV ψ f' (omegaSet hV))
      (isInfGraphPath_compFn_of_isGraphIsoFun hV hψ hf')
    refine ⟨N, hN, fun n hn hNn ↦ ?_⟩
    have heq := congrArg (fnApp hV φ) (hN_eq n hn hNn)
    rwa [fnApp_compFn hV hf'.1 hψ.1.isMapInto hn,
      fnApp_invFn_right hV hφ.1 (fnApp_mem_of_isMapInto hV hf'.1 hn).2,
      fnApp_invFn_right hV hφ.1 hb'] at heq

end PathAndWFProps

section PathAndWFFormulas

private def eqOmegaSetB {n : ℕ} (w : Fin n) : Language.set.BoundedFormula Empty n :=
  ((bmem (Fin.last n) w.castSucc).iff (BoundedFormula.memOmegaSetB (Fin.last n))).all

private lemma realize_eqOmegaSetB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (w : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (eqOmegaSetB w).Realize v xs ↔ xs w = omegaSet hV := by
  simp only [eqOmegaSetB, BoundedFormula.realize_all, BoundedFormula.realize_iff, realize_bmem,
    BoundedFormula.realize_memOmegaSetB hV, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨ext_of_model hV, fun h _ ↦ h ▸ Iff.rfl⟩

private def isInfGraphPathB2 : Language.set.BoundedFormula Empty 2 :=
  let f9 : Fin 9 := (1 : Fin 2).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let stepBody : Language.set.BoundedFormula Empty 6 :=
    BoundedFormula.letExistsB (BoundedFormula.isSuccB (Fin.last 6) (Fin.last 5).castSucc)
      ((BoundedFormula.isAppliedB f9 (Fin.last 5).castSucc.castSucc.castSucc (Fin.last 7).castSucc ⊓
        BoundedFormula.isAppliedB f9 (Fin.last 6).castSucc.castSucc (Fin.last 8) ⊓
        BoundedFormula.isAppliedB (Fin.last 4).castSucc.castSucc.castSucc.castSucc
          (Fin.last 7).castSucc (Fin.last 8)).ex.ex)
  BoundedFormula.letExistsB (eqOmegaSetB (Fin.last 2))
    (BoundedFormula.letExistsB
      (BoundedFormula.eqGraphVertB (Fin.last 3) (0 : Fin 2).castSucc.castSucc)
      (BoundedFormula.letExistsB (BoundedFormula.eqGraphEdgeB (Fin.last 4)
          (0 : Fin 2).castSucc.castSucc.castSucc)
        (BoundedFormula.isMapIntoB (1 : Fin 2).castSucc.castSucc.castSucc
            (Fin.last 2).castSucc.castSucc (Fin.last 3).castSucc ⊓
          BoundedFormula.bdAllB (Fin.last 2).castSucc.castSucc stepBody)))

/-- Syntactic `Language.set.BoundedFormula` asserting `IsInfGraphPath hV (xs g) (xs f)`. -/
def isInfGraphPathB {n : ℕ} (g f : Fin n) : Language.set.BoundedFormula Empty n :=
  BoundedFormula.plug2 isInfGraphPathB2 g f

@[simp] theorem realize_isInfGraphPathB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (g f : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isInfGraphPathB g f).Realize v xs ↔ IsInfGraphPath hV (xs g) (xs f) := by
  simp only [isInfGraphPathB, isInfGraphPathB2, BoundedFormula.realize_plug2,
    BoundedFormula.realize_letExistsB, realize_eqOmegaSetB hV,
    BoundedFormula.realize_eqGraphVertB hV, BoundedFormula.realize_eqGraphEdgeB hV,
    BoundedFormula.realize_inf, BoundedFormula.realize_isMapIntoB hV, BoundedFormula.realize_bdAllB,
    BoundedFormula.realize_isSuccB, BoundedFormula.realize_ex, BoundedFormula.realize_isAppliedB,
    isKuratowskiPair_iff_eq hV, Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero,
    Matrix.cons_val_one, isInfGraphPath_iff]
  refine ⟨?_, fun ⟨hmap, hstep⟩ ↦ ⟨omegaSet hV, rfl, graphVert hV (xs g), rfl,
      graphEdge hV (xs g), rfl, hmap, fun k hk ↦ ⟨succSet hV k, fun _ ↦ setMem_succSet_iff hV,
        _, _, ⟨⟨_, (fnApp_mem_of_isMapInto hV hmap hk).1, rfl⟩,
         ⟨_, (fnApp_mem_of_isMapInto hV hmap (succSet_mem_omegaSet hV hk)).1, rfl⟩⟩,
        _, hstep k hk, rfl⟩⟩⟩
  rintro ⟨_, rfl, _, rfl, _, rfl, hmap, hstep⟩; refine ⟨hmap, fun k hk ↦ ?_⟩
  obtain ⟨sn, hsn, x, y, ⟨⟨_, hkx, rfl⟩, ⟨_, hsny, rfl⟩⟩, _, hxy, rfl⟩ := hstep k hk
  have hsn_eq : sn = succSet hV k :=
    ext_of_model hV fun z ↦ (hsn z).trans (setMem_succSet_iff hV).symm; subst hsn_eq
  rwa [fnApp_eq_of_mem hV (isMapInto_isFn hV hmap) hkx,
    fnApp_eq_of_mem hV (isMapInto_isFn hV hmap) hsny]

theorem UniformFODef.isInfGraphPath {n : ℕ} (g f : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsInfGraphPath hV (xs g) (xs f)) :=
  (UniformFODef.of_formula (isInfGraphPathB g f)).congr
    fun _ _ hV _ ↦ realize_isInfGraphPathB hV g f _ _

/-- Syntactic `Language.set.BoundedFormula` asserting `IsWFGraph hV (xs g)`. -/
def isWFGraphB {n : ℕ} (g : Fin n) : Language.set.BoundedFormula Empty n :=
  BoundedFormula.isAPGB g ⊓ (isInfGraphPathB g.castSucc (Fin.last n)).ex.not

@[simp] theorem realize_isWFGraphB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (g : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isWFGraphB g).Realize v xs ↔ IsWFGraph hV (xs g) := by
  simp only [isWFGraphB, BoundedFormula.realize_inf, BoundedFormula.realize_isAPGB hV,
    BoundedFormula.realize_not, BoundedFormula.realize_ex, realize_isInfGraphPathB hV,
    Fin.snoc_last, Fin.snoc_castSucc, isWFGraph_iff]

theorem UniformFODef.isWFGraph {n : ℕ} (g : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsWFGraph hV (xs g)) :=
  (UniformFODef.of_formula (isWFGraphB g)).congr fun _ _ hV _ ↦ realize_isWFGraphB hV g _ _

private def isDescVertB (eqQ : Language.set.BoundedFormula Empty 1) {n : ℕ} (g a : Fin n) :
    Language.set.BoundedFormula Empty n :=
  BoundedFormula.letExistsB (BoundedFormula.eqGraphVertB (Fin.last n) g.castSucc)
    (bmem a.castSucc (Fin.last n)) ⊓
  BoundedFormula.letExistsB (BoundedFormula.plug1 eqQ (Fin.last n))
    (BoundedFormula.letExistsB
      (BoundedFormula.eqDescSubgraphB (Fin.last (n + 1)) g.castSucc.castSucc a.castSucc.castSucc)
      (BoundedFormula.isGraphIsoB (Fin.last (n + 1)) (Fin.last n).castSucc))

private lemma realize_isDescVertB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (eqQ : Language.set.BoundedFormula Empty 1) (q : V)
    (hq : ∀ x : V, eqQ.Realize Empty.elim ![x] ↔ x = q) {n : ℕ} (g a : Fin n)
    (v : Empty → V) (xs : Fin n → V) :
    (isDescVertB eqQ g a).Realize v xs ↔
      xs a ∈ₛ graphVert hV (xs g) ∧ IsGraphIso hV (descSubgraph hV (xs g) (xs a)) q := by
  have hv : v = Empty.elim := Subsingleton.elim _ _; subst hv
  simp only [isDescVertB, BoundedFormula.realize_inf, BoundedFormula.realize_letExistsB,
    BoundedFormula.realize_eqGraphVertB hV, realize_bmem, BoundedFormula.realize_plug1, hq,
    BoundedFormula.realize_eqDescSubgraphB hV, BoundedFormula.realize_isGraphIsoB hV,
    Fin.snoc_last, Fin.snoc_castSucc]
  exact and_congr ⟨fun ⟨_, rfl, ha⟩ ↦ ha, fun ha ↦ ⟨_, rfl, ha⟩⟩
    ⟨fun ⟨_, rfl, _, rfl, h⟩ ↦ h, fun h ↦ ⟨_, rfl, _, rfl, h⟩⟩

private def isQuasiWFGraphB1 : Language.set.BoundedFormula Empty 1 :=
  let q1B := eqQNatB 1 0
  let uniqQ1 := (isDescVertB q1B (0 : Fin 1).castSucc (Fin.last 1) ⊓
    (isDescVertB q1B (0 : Fin 1).castSucc.castSucc (Fin.last 2) ⟹
      beq (Fin.last 2) (Fin.last 1).castSucc).all).ex
  let stab := (isDescVertB q1B (0 : Fin 1).castSucc (Fin.last 1) ⟹
    (isInfGraphPathB (0 : Fin 1).castSucc.castSucc (Fin.last 2) ⟹
      (BoundedFormula.memOmegaSetB (Fin.last 3) ⊓
        (BoundedFormula.memOmegaSetB (Fin.last 4) ⟹
          (bmem (Fin.last 3).castSucc (Fin.last 4) ⊔ beq (Fin.last 3).castSucc (Fin.last 4)) ⟹
          BoundedFormula.isAppliedB (Fin.last 2).castSucc.castSucc (Fin.last 4)
            (Fin.last 1).castSucc.castSucc.castSucc).all).ex).all).all
  isWFGraphB (0 : Fin 1) ⊔ (BoundedFormula.isAPGB 0 ⊓ uniqQ1 ⊓ stab)

/-- Syntactic `Language.set.BoundedFormula` asserting `IsQuasiWFGraph hV (xs g)`. -/
def isQuasiWFGraphB {n : ℕ} (g : Fin n) : Language.set.BoundedFormula Empty n :=
  BoundedFormula.plug1 isQuasiWFGraphB1 g

@[simp] theorem realize_isQuasiWFGraphB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (g : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isQuasiWFGraphB g).Realize v xs ↔ IsQuasiWFGraph hV (xs g) := by
  have hq1 : ∀ x : V, (eqQNatB 1 (0 : Fin 1)).Realize Empty.elim ![x] ↔ x = qNat hV 1 := fun x ↦
    (realize_eqQNatB hV 1 0 Empty.elim ![x]).trans Iff.rfl
  simp only [isQuasiWFGraphB, isQuasiWFGraphB1, BoundedFormula.realize_plug1,
    BoundedFormula.realize_sup, realize_isWFGraphB hV, BoundedFormula.realize_inf,
    BoundedFormula.realize_isAPGB hV, BoundedFormula.realize_ex, realize_isDescVertB hV _ _ hq1,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_beq,
    realize_isInfGraphPathB hV, BoundedFormula.realize_memOmegaSetB hV, realize_bmem,
    BoundedFormula.realize_isAppliedB, isKuratowskiPair_iff_eq hV, Fin.snoc_last,
    Fin.snoc_castSucc, Matrix.cons_val_zero, isQuasiWFGraph_iff, and_assoc, and_imp]
  refine or_congr_right (and_congr_right fun _ ↦ and_congr
    (exists_congr fun _ ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun y ⟨y1, y2⟩ ↦ h3 y y1 y2⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, fun y y1 y2 ↦ h3 y ⟨y1, y2⟩⟩⟩)
    (forall_congr' fun a ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      forall_congr' fun f ↦ imp_congr_right fun hf ↦ exists_congr fun N ↦
        and_congr_right fun _ ↦ forall_congr' fun k ↦ imp_congr_right fun hk ↦
          imp_congr_right fun _ ↦
            ⟨fun ⟨_, hm, heq⟩ ↦ fnApp_eq_of_mem hV (isMapInto_isFn hV hf.1) (heq ▸ hm),
             fun heq ↦ ⟨_, heq ▸ (fnApp_mem_of_isMapInto hV hf.1 hk).1, rfl⟩⟩))

theorem UniformFODef.isQuasiWFGraph {n : ℕ} (g : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsQuasiWFGraph hV (xs g)) :=
  (UniformFODef.of_formula (isQuasiWFGraphB g)).congr
    fun _ _ hV _ ↦ realize_isQuasiWFGraphB hV g _ _

end PathAndWFFormulas

/-! ### 2. Mostowski Collapse Lemma and Structural Lemmas -/

section MostowskiCollapse

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- Every descendant subgraph of an extensional APG is extensional. -/
theorem isGraphExt_descSubgraph {g a : V} (hext : IsGraphExt hV g) (ha : a ∈ₛ graphVert hV g) :
    IsGraphExt hV (descSubgraph hV g a) := by
  refine (isGraphExt_iff hV).mpr ⟨isAPG_descSubgraph hV hext.1.isDirectedGraph ha,
    fun b₁ b₂ hb₁ hb₂ hch ↦ ?_⟩
  rw [graphChildren_descSubgraph hV hb₁, graphChildren_descSubgraph hV hb₂] at hch
  exact hext.2 b₁ b₂ ((setMem_graphVert_descSubgraph_iff hV).mp hb₁).1
    ((setMem_graphVert_descSubgraph_iff hV).mp hb₂).1 hch

private lemma omegaChain_proj {g A h : V}
    (hA_sub : ∀ p : V, p ∈ₛ A → ∃ u v : V,
      u ∈ₛ graphVert hV g ∧ v ∈ₛ graphVert hV g ∧ p = kuratowskiPair hV u v)
    (hh_map : IsMapInto hV h (omegaSet hV) A)
    (hh_edge : ∀ n : V, n ∈ₛ omegaSet hV → ∃ u₁ v₁ u₂ v₂ : V,
      fnApp hV h n = kuratowskiPair hV u₁ v₁ ∧ fnApp hV h (succSet hV n) = kuratowskiPair hV u₂ v₂ ∧
      kuratowskiPair hV u₁ u₂ ∈ₛ graphEdge hV g ∧ kuratowskiPair hV v₁ v₂ ∈ₛ graphEdge hV g) :
    ∃ p₁ p₂ : V, IsInfGraphPath hV g p₁ ∧ IsInfGraphPath hV g p₂ ∧
      ∀ n : V, n ∈ₛ omegaSet hV →
        fnApp hV h n = kuratowskiPair hV (fnApp hV p₁ n) (fnApp hV p₂ n) := by
  have build : ∀ isLeft : Bool, ∃ p : V, IsMapInto hV p (omegaSet hV) (graphVert hV g) ∧
      ∀ n u v : V, n ∈ₛ omegaSet hV → fnApp hV h n = kuratowskiPair hV u v →
        fnApp hV p n = (if isLeft then u else v) := fun isLeft ↦ by
    have hsel : FODefOn V (fun ys : Fin 6 → V ↦ ys 2 = if isLeft then ys 3 else ys 4) := by
      cases isLeft <;> [exact FODefOn.of_eq 2 4; exact FODefOn.of_eq 2 3]
    have hP : FODefOn V (fun xs : Fin 3 → V ↦ ∃ u v : V,
        kuratowskiPair hV (xs 1) (kuratowskiPair hV u v) ∈ₛ xs 0 ∧
        xs 2 = if isLeft then u else v) :=
      ((FODefOn.eq_kuratowskiPair hV 5 3 4).and
        ((FODefOn.mem_kuratowskiPair hV 0 1 5).and hsel)).ex.ex.ex.congr fun _ ↦ exists₂_congr
          fun _ _ ↦ ⟨fun ⟨_, hz, hm, heq⟩ ↦ ⟨hz ▸ hm, heq⟩, fun ⟨hm, heq⟩ ↦ ⟨_, rfl, hm, heq⟩⟩
    obtain ⟨p, hp_map, hp_p⟩ := exists_omegaSeq_of_FODef hV hP ![h] (graphVert hV g) fun k hk ↦ by
      obtain ⟨u, v, hu, hv, heq⟩ := hA_sub _ (fnApp_mem_of_isMapInto hV hh_map hk).2
      refine ⟨_, by cases isLeft <;> [exact hv; exact hu],
        ⟨u, v, heq ▸ (fnApp_mem_of_isMapInto hV hh_map hk).1, rfl⟩, fun y' ⟨u', v', hm', hy'⟩ ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp ((isMapInto_isFn hV hh_map).2 k _ _ hm'
        (heq ▸ (fnApp_mem_of_isMapInto hV hh_map hk).1))
      exact hy'
    refine ⟨p, hp_map, fun n u v hn hfn ↦ ?_⟩
    obtain ⟨u', v', hm', heq⟩ := hp_p n hn
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp
      ((fnApp_eq_of_mem hV (isMapInto_isFn hV hh_map) hm').symm.trans hfn)
    exact heq
  obtain ⟨p₁, hp₁_m, hp₁_a⟩ := build true; obtain ⟨p₂, hp₂_m, hp₂_a⟩ := build false
  refine ⟨p₁, p₂, ⟨hp₁_m, fun n hn ↦ ?_⟩, ⟨hp₂_m, fun n hn ↦ ?_⟩, fun n hn ↦ ?_⟩
  · obtain ⟨u₁, v₁, u₂, v₂, h1, h2, hed, _⟩ := hh_edge n hn
    rwa [hp₁_a n u₁ v₁ hn h1, hp₁_a _ u₂ v₂ (succSet_mem_omegaSet hV hn) h2]
  · obtain ⟨u₁, v₁, u₂, v₂, h1, h2, _, hed⟩ := hh_edge n hn
    rwa [hp₂_a n u₁ v₁ hn h1, hp₂_a _ u₂ v₂ (succSet_mem_omegaSet hV hn) h2]
  · obtain ⟨u, v, _, _, heq⟩ := hA_sub _ (fnApp_mem_of_isMapInto hV hh_map hn).2
    rwa [hp₁_a n u v hn heq, hp₂_a n u v hn heq]

private noncomputable def isoDiffPairs (g : V) : V :=
  let hP_A : FODefOn V (fun xs : Fin 2 → V ↦ ∃ u v d₁ d₂ : V, xs 1 = kuratowskiPair hV u v ∧
      u ≠ v ∧ d₁ = descSubgraph hV (xs 0) u ∧ d₂ = descSubgraph hV (xs 0) v ∧
      IsGraphIso hV d₁ d₂) :=
    (((FODefOn.eq_kuratowskiPair hV 1 2 3).and ((FODefOn.of_eq 2 3).not.and
      (((UniformFODef.eq_descSubgraph 4 0 2).foDefOn V hV).and
        (((UniformFODef.eq_descSubgraph 5 0 3).foDefOn V hV).and
          ((UniformFODef.isGraphIso (4 : Fin 6) 5).foDefOn V hV))))).ex.ex.ex.ex).congr
      fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
        exists_congr fun _ ↦ Iff.rfl
  FODefOn.sepSet hV hP_A ![g] (cartProd hV (graphVert hV g) (graphVert hV g))

private lemma kuratowskiPair_mem_isoDiffPairs_iff {g u v : V} :
    kuratowskiPair hV u v ∈ₛ isoDiffPairs hV g ↔ u ∈ₛ graphVert hV g ∧ v ∈ₛ graphVert hV g ∧
      u ≠ v ∧ IsGraphIso hV (descSubgraph hV g u) (descSubgraph hV g v) := by
  dsimp only [isoDiffPairs]; rw [mem_cartProd_sep]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨u', v', d₁, d₂, e, hne, hd₁, hd₂, h⟩ ↦ ?_,
     fun ⟨hne, h⟩ ↦ ⟨u, v, _, _, rfl, hne, rfl, rfl, h⟩⟩
  change kuratowskiPair hV u v = kuratowskiPair hV u' v' at e
  obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp e
  change d₁ = descSubgraph hV g u at hd₁; subst hd₁
  change d₂ = descSubgraph hV g v at hd₂; subst hd₂
  exact ⟨hne, h⟩

private lemma isoDiffPairs_sub {g p : V} (hp : p ∈ₛ isoDiffPairs hV g) :
    ∃ u v : V, u ∈ₛ graphVert hV g ∧ v ∈ₛ graphVert hV g ∧ p = kuratowskiPair hV u v := by
  dsimp only [isoDiffPairs] at hp
  exact (setMem_cartProd_iff hV).mp ((FODefOn.setMem_sepSet_iff (hV := hV)).mp hp).1

private lemma isoDiff_step {g u v : V} (hg : IsAPG hV g) (hu : u ∈ₛ graphVert hV g)
    (hv : v ∈ₛ graphVert hV g)
    (hw : ∃ w : V, w ∈ₛ graphChildren hV g u ∧ ¬ (w ∈ₛ graphChildren hV g v))
    (hiso : IsGraphIso hV (descSubgraph hV g u) (descSubgraph hV g v)) :
    ∃ u' v' : V, kuratowskiPair hV u' v' ∈ₛ isoDiffPairs hV g ∧
      kuratowskiPair hV u u' ∈ₛ graphEdge hV g ∧ kuratowskiPair hV v v' ∈ₛ graphEdge hV g := by
  obtain ⟨w, hw_u, hw_not_v⟩ := hw; obtain ⟨_, _, f, hf⟩ := hiso
  have hu_s := (setMem_graphVert_descSubgraph_iff hV).mpr ⟨hu, reachableInGraph_self hV hu⟩
  obtain ⟨hw_v, hw_ed⟩ := (setMem_graphChildren_iff hV).mp hw_u
  have hw_s := (setMem_graphVert_descSubgraph_iff hV).mpr
    ⟨hw_v, reachableInGraph_of_edge hV hu hw_v hw_ed⟩
  have hw'_s := (fnApp_mem_of_isMapInto hV hf.1.isMapInto hw_s).2
  have hw'_v := ((setMem_graphVert_descSubgraph_iff hV).mp hw'_s).1
  have hed := (hf.2.2 u w hu_s hw_s).mp
    ((kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mpr ⟨hw_ed, hu_s, hw_s⟩)
  rw [show fnApp hV f u = v from by simpa [graphPoint_descSubgraph] using hf.2.1,
    kuratowskiPair_mem_graphEdge_descSubgraph_iff] at hed
  have hiso_w := isGraphIso_descSubgraph hV (isAPG_descSubgraph hV hg.isDirectedGraph hu)
    (isAPG_descSubgraph hV hg.isDirectedGraph hv) hf hw_s
  rw [descSubgraph_descSubgraph hV hg.isDirectedGraph hu hw_s,
    descSubgraph_descSubgraph hV hg.isDirectedGraph hv hw'_s] at hiso_w
  exact ⟨w, fnApp hV f w, (kuratowskiPair_mem_isoDiffPairs_iff hV).mpr ⟨hw_v, hw'_v, fun heq ↦
    hw_not_v (heq ▸ (setMem_graphChildren_iff hV).mpr ⟨hw'_v, hed.1⟩), hiso_w⟩, hw_ed, hed.1⟩

/-- **Mostowski Collapse Lemma** for extensional quasi-well-founded APGs (`main.tex:605`):
every extensional quasi-well-founded APG is $\cong$-extensional. -/
theorem isGraphIso_of_isGraphExt_of_isQuasiWFGraph {g : V}
    (hext : IsGraphExt hV g) (hqwf : IsQuasiWFGraph hV g) : IsGraphIsoExt hV g := by
  have hg := hext.1
  refine (isGraphIsoExt_iff hV).mpr ⟨hg, fun x y hx hy hiso ↦ by_contra fun hxy ↦ ?_⟩
  let A := isoDiffPairs hV g
  have hP_R : FODefOn V (fun xs : Fin 2 → V ↦ ∃ p₁ p₂ u₁ v₁ u₂ v₂ : V,
      xs 1 = kuratowskiPair hV p₁ p₂ ∧ p₁ = kuratowskiPair hV u₁ v₁ ∧
      p₂ = kuratowskiPair hV u₂ v₂ ∧ kuratowskiPair hV u₁ u₂ ∈ₛ xs 0 ∧
      kuratowskiPair hV v₁ v₂ ∈ₛ xs 0) :=
    (((FODefOn.eq_kuratowskiPair hV 1 2 3).and ((FODefOn.eq_kuratowskiPair hV 2 4 5).and
      ((FODefOn.eq_kuratowskiPair hV 3 6 7).and ((FODefOn.mem_kuratowskiPair hV 0 4 6).and
        (FODefOn.mem_kuratowskiPair hV 0 5 7))))).ex.ex.ex.ex.ex.ex).congr
      fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
        exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ Iff.rfl
  let R := FODefOn.sepSet hV hP_R ![graphEdge hV g] (cartProd hV A A)
  have hR_mem : ∀ u₁ v₁ u₂ v₂ : V,
      kuratowskiPair hV (kuratowskiPair hV u₁ v₁) (kuratowskiPair hV u₂ v₂) ∈ₛ R ↔
        kuratowskiPair hV u₁ v₁ ∈ₛ A ∧ kuratowskiPair hV u₂ v₂ ∈ₛ A ∧
        kuratowskiPair hV u₁ u₂ ∈ₛ graphEdge hV g ∧ kuratowskiPair hV v₁ v₂ ∈ₛ graphEdge hV g :=
    fun u₁' v₁' u₂' v₂' ↦ by
      dsimp only [R]; rw [mem_cartProd_sep]; refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
        ⟨fun ⟨p₁, p₂, u₁, v₁, u₂, v₂, e1, e2, e3, h1, h2⟩ ↦ by
          change kuratowskiPair hV (kuratowskiPair hV u₁' v₁') (kuratowskiPair hV u₂' v₂') =
            kuratowskiPair hV p₁ p₂ at e1
          change p₁ = kuratowskiPair hV u₁ v₁ at e2; change p₂ = kuratowskiPair hV u₂ v₂ at e3
          obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp e1
          obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp e2
          obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp e3; exact ⟨h1, h2⟩,
         fun h ↦ ⟨_, _, _, _, _, _, rfl, rfl, rfl, h⟩⟩
  have hserial : ∀ p : V, p ∈ₛ A → ∃ q : V, q ∈ₛ A ∧ kuratowskiPair hV p q ∈ₛ R := fun p hp ↦ by
    obtain ⟨u, v, _, _, rfl⟩ := isoDiffPairs_sub hV hp
    obtain ⟨hu, hv, huv_ne, huv_iso⟩ := (kuratowskiPair_mem_isoDiffPairs_iff hV).mp hp
    by_cases h1 : ∃ w : V, w ∈ₛ graphChildren hV g u ∧ ¬ (w ∈ₛ graphChildren hV g v)
    · obtain ⟨u', v', hA', hu', hv'⟩ := isoDiff_step hV hg hu hv h1 huv_iso
      exact ⟨_, hA', (hR_mem u v u' v').mpr ⟨hp, hA', hu', hv'⟩⟩
    · have h2 : ∃ w : V, w ∈ₛ graphChildren hV g v ∧ ¬ (w ∈ₛ graphChildren hV g u) :=
        by_contra fun hno ↦ by
          push Not at hno h1
          exact huv_ne (hext.2 u v hu hv (ext_of_model hV fun w ↦ ⟨h1 w, hno w⟩))
      obtain ⟨v', u', hA', hv', hu'⟩ := isoDiff_step hV hg hv hu h2 (isGraphIso_symm hV huv_iso)
      obtain ⟨hv'_v, hu'_v, hvu_ne, hvu_iso⟩ := (kuratowskiPair_mem_isoDiffPairs_iff hV).mp hA'
      have hA'' := (kuratowskiPair_mem_isoDiffPairs_iff hV).mpr
        ⟨hu'_v, hv'_v, hvu_ne.symm, isGraphIso_symm hV hvu_iso⟩
      exact ⟨_, hA'', (hR_mem u v u' v').mpr ⟨hp, hA'', hu', hv'⟩⟩
  obtain ⟨h, hh_map, _, hh_step⟩ := exists_omega_chain_of_total hV
    ((kuratowskiPair_mem_isoDiffPairs_iff hV).mpr ⟨hx, hy, hxy, hiso⟩) hserial
  obtain ⟨p₁, p₂, hp₁, hp₂, hp_eq⟩ := omegaChain_proj hV (fun _ ↦ isoDiffPairs_sub hV) hh_map
    fun n hn ↦ by
      obtain ⟨u₁, v₁, _, _, h1⟩ := isoDiffPairs_sub hV (fnApp_mem_of_isMapInto hV hh_map hn).2
      obtain ⟨u₂, v₂, _, _, h2⟩ :=
        isoDiffPairs_sub hV (fnApp_mem_of_isMapInto hV hh_map (succSet_mem_omegaSet hV hn)).2
      have hr := hh_step n hn; rw [h1, h2, hR_mem] at hr
      exact ⟨u₁, v₁, u₂, v₂, h1, h2, hr.2.2.1, hr.2.2.2⟩
  have hne_all : ∀ n : V, n ∈ₛ omegaSet hV → fnApp hV p₁ n ≠ fnApp hV p₂ n := fun n hn heq ↦ by
    have ha := (fnApp_mem_of_isMapInto hV hh_map hn).2
    rw [hp_eq n hn, heq, kuratowskiPair_mem_isoDiffPairs_iff] at ha; exact ha.2.2.1 rfl
  rcases hqwf with hwf | ⟨_, ⟨a, ⟨ha_v, ha_iso⟩, _⟩, hstab⟩
  · exact hwf.2 ⟨p₁, hp₁⟩
  · obtain ⟨N₁, hN₁, h1_eq⟩ := hstab a ha_v ha_iso p₁ hp₁
    obtain ⟨N₂, hN₂, h2_eq⟩ := hstab a ha_v ha_iso p₂ hp₂
    rcases mem_omegaSet_trichotomy hV hN₁ hN₂ with h12 | rfl | h21
    · exact hne_all N₂ hN₂ ((h1_eq N₂ hN₂ (Or.inl h12)).trans (h2_eq N₂ hN₂ (Or.inr rfl)).symm)
    · exact hne_all N₁ hN₁ ((h1_eq N₁ hN₁ (Or.inr rfl)).trans (h2_eq N₁ hN₁ (Or.inr rfl)).symm)
    · exact hne_all N₁ hN₁ ((h1_eq N₁ hN₁ (Or.inr rfl)).trans (h2_eq N₁ hN₁ (Or.inl h21)).symm)

private lemma singleton_bij_empty {g s : V} (hg : IsAPG hV g)
    (hvert : graphVert hV g = singletonSet hV (graphPoint hV g))
    (hs : s = singletonSet hV (emptySet hV)) :
    let f := singletonSet hV (kuratowskiPair hV (graphPoint hV g) (emptySet hV))
    IsBijInto hV f (graphVert hV g) s ∧ fnApp hV f (graphPoint hV g) = emptySet hV := by
  let f := singletonSet hV (kuratowskiPair hV (graphPoint hV g) (emptySet hV))
  have hf_mem : ∀ x y : V, kuratowskiPair hV x y ∈ₛ f ↔ x = graphPoint hV g ∧ y = emptySet hV :=
    fun _ _ ↦ by dsimp only [f]; rw [setMem_singletonSet_iff, kuratowskiPair_inj]
  have hf_map : IsMapInto hV f (graphVert hV g) s := (isMapInto_iff hV).mpr
    ⟨fun _ hp ↦ by rw [setMem_singletonSet_iff] at hp; exact ⟨_, _, hg.point_mem,
        hs.symm ▸ (setMem_singletonSet_iff hV).mpr rfl, hp⟩,
     fun x hx ↦ by
       rw [hvert, setMem_singletonSet_iff] at hx; subst hx
       exact ⟨emptySet hV, (hf_mem _ _).mpr ⟨rfl, rfl⟩, fun _ hy ↦ ((hf_mem _ _).mp hy).2⟩⟩
  have hf_pt : fnApp hV f (graphPoint hV g) = emptySet hV :=
    fnApp_eq_of_mem hV (isMapInto_isFn hV hf_map) ((hf_mem _ _).mpr ⟨rfl, rfl⟩)
  exact ⟨(isBijInto_iff_fnApp hV).mpr ⟨hf_map, fun x₁ x₂ hx₁ hx₂ _ ↦ by
      rw [hvert, setMem_singletonSet_iff] at hx₁ hx₂; exact hx₁.trans hx₂.symm, fun y hy ↦ by
      rw [hs, setMem_singletonSet_iff] at hy; subst hy
      exact ⟨graphPoint hV g, hg.point_mem, hf_pt⟩⟩,
    hf_pt⟩

/-- Any APG with singleton vertex set `{p_g}` and self-loop `(p_g, p_g) ∈ E_g` is isomorphic to
`Q_1`. -/
theorem isGraphIso_qNat_one_of_vert_singleton_loop {g : V} (hg : IsAPG hV g)
    (hvert : graphVert hV g = singletonSet hV (graphPoint hV g))
    (hloop : kuratowskiPair hV (graphPoint hV g) (graphPoint hV g) ∈ₛ graphEdge hV g) :
    IsGraphIso hV g (qNat hV 1) := by
  obtain ⟨hf_bij, hf_pt⟩ := singleton_bij_empty hV hg hvert (graphVert_qNat_one hV)
  refine ⟨hg, isAPG_qNat hV (le_refl 1), _, hf_bij, hf_pt.trans (graphPoint_qNat hV 1).symm,
    fun a b ha hb ↦ ?_⟩
  rw [hvert, setMem_singletonSet_iff] at ha hb; subst ha; subst hb
  rw [hf_pt, graphEdge_qNat, kuratowskiPair_mem_qEdge_iff, natEmbed_one, setMem_singletonSet_iff]
  exact ⟨fun _ ↦ ⟨rfl, rfl, Or.inl rfl⟩, fun _ ↦ hloop⟩

/-- Any APG whose root has no children is isomorphic to $G_\varnothing$. -/
theorem isGraphIso_gEmpty_of_children_empty {g : V} (hg : IsAPG hV g)
    (hch : graphChildren hV g (graphPoint hV g) = emptySet hV) :
    IsGraphIso hV g (gEmpty hV) := by
  have hvert : graphVert hV g = singletonSet hV (graphPoint hV g) := ext_of_model hV fun u ↦ by
    rw [setMem_singletonSet_iff]; refine ⟨fun hu ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ hg.point_mem⟩
    obtain ⟨_, hc, _⟩ := reachable_child_of_nonroot hV hg hu hne
    rw [hch] at hc; exact not_setMem_emptySet hV _ hc
  obtain ⟨hf_bij, hf_pt⟩ := singleton_bij_empty hV hg hvert (graphVert_gEmpty hV)
  refine ⟨hg, isAPG_gEmpty hV, _, hf_bij, hf_pt.trans (graphPoint_gEmpty hV).symm,
    fun a b ha hb ↦ ?_⟩
  rw [hvert, setMem_singletonSet_iff] at ha hb; subst ha; subst hb; rw [hf_pt, graphEdge_gEmpty]
  exact ⟨fun hed ↦ (not_setMem_emptySet hV _
      (hch ▸ (setMem_graphChildren_iff hV).mpr ⟨hg.point_mem, hed⟩)).elim,
    fun hed ↦ (not_setMem_emptySet hV _ hed).elim⟩

private lemma exists_periodic_cycle_infPath {g u k v : V}
    (hup : kuratowskiPair hV u (graphPoint hV g) ∈ₛ graphEdge hV g)
    (hp : IsGraphPath hV g k (graphPoint hV g) u v) :
    ∃ f : V, IsInfGraphPath hV g f ∧ ∀ N : V, N ∈ₛ omegaSet hV →
      ∃ n : V, n ∈ₛ omegaSet hV ∧ (N ∈ₛ n ∨ N = n) ∧ fnApp hV f n = graphPoint hV g := by
  obtain ⟨hk, hvMap, hv0, hvk, hvEdge⟩ := hp; let A := succSet hV k
  have hAω := succSet_mem_omegaSet hV hk
  have hPR : FODefOn V (fun xs : Fin 2 → V ↦ ∃ i j : V, xs 1 = kuratowskiPair hV i j ∧
      ((i = xs 0 ∧ j = emptySet hV) ∨ (i ≠ xs 0 ∧ j = succSet hV i))) :=
    ((FODefOn.eq_kuratowskiPair hV 1 2 3).and (((FODefOn.of_eq 2 0).and
      (FODefOn.eq_emptySet hV 3)).or
      (((FODefOn.of_eq 2 0).not).and (FODefOn.eq_succSet hV 3 2)))).ex.ex
  let R := FODefOn.sepSet hV hPR ![k] (cartProd hV A A)
  have hR_mem : ∀ i j : V, kuratowskiPair hV i j ∈ₛ R ↔ i ∈ₛ A ∧ j ∈ₛ A ∧
      ((i = k ∧ j = emptySet hV) ∨ (i ≠ k ∧ j = succSet hV i)) := fun _ _ ↦ by
    dsimp only [R]; rw [mem_cartProd_sep]; exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun ⟨_, _, e, h⟩ ↦ by obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp e; exact h,
       fun h ↦ ⟨_, _, rfl, h⟩⟩
  obtain ⟨idx, hidx_map, _, hidx_step⟩ := exists_omega_chain_of_total hV
    (omegaSet_zero_mem_succ hV hk) fun i hi ↦ by
      by_cases hik : i = k
      · exact ⟨_, omegaSet_zero_mem_succ hV hk,
          (hR_mem i _).mpr ⟨hi, omegaSet_zero_mem_succ hV hk, Or.inl ⟨hik, rfl⟩⟩⟩
      · have hs := (setMem_succSet_iff hV).mpr
          (omegaSet_succ_mem_or_eq hV hk (((setMem_succSet_iff hV).mp hi).resolve_right hik))
        exact ⟨_, hs, (hR_mem i _).mpr ⟨hi, hs, Or.inr ⟨hik, rfl⟩⟩⟩
  have hidx_next : ∀ n : V, n ∈ₛ omegaSet hV →
      (fnApp hV idx n = k ∧ fnApp hV idx (succSet hV n) = emptySet hV) ∨
        (fnApp hV idx n ≠ k ∧ fnApp hV idx (succSet hV n) = succSet hV (fnApp hV idx n)) :=
    fun n hn ↦ ((hR_mem _ _).mp (hidx_step n hn)).2.2
  let f := compFn hV v idx (omegaSet hV)
  have hf_app : ∀ n : V, n ∈ₛ omegaSet hV → fnApp hV f n = fnApp hV v (fnApp hV idx n) :=
    fun n hn ↦ fnApp_compFn hV hidx_map hvMap hn
  refine ⟨f, ⟨compFn_isMapInto hV hidx_map hvMap, fun n hn ↦ ?_⟩, fun N hN ↦ ?_⟩
  · rw [hf_app n hn, hf_app (succSet hV n) (succSet_mem_omegaSet hV hn)]
    rcases hidx_next n hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, hvk, hv0]; exact hup
    · rw [h2]; exact hvEdge _
        (((setMem_succSet_iff hV).mp (fnApp_mem_of_isMapInto hV hidx_map hn).2).resolve_right h1)
  · have hP_reach : FODefOn V (fun xs : Fin 5 → V ↦
        (xs 4 ∈ₛ xs 0 ∧ (xs 2 ∈ₛ xs 4 ∨ xs 2 = xs 4)) → ∃ n : V, n ∈ₛ omegaSet hV ∧
          (xs 1 ∈ₛ n ∨ xs 1 = n) ∧ kuratowskiPair hV n (xs 4) ∈ₛ xs 3) :=
      ((FODefOn.of_mem 4 0).and ((FODefOn.of_mem 2 4).or (FODefOn.of_eq 2 4))).imp
        ((((UniformFODef.mem_omegaSet 5).foDefOn V hV).and
          (((FODefOn.of_mem 1 5).or (FODefOn.of_eq 1 5)).and
            (FODefOn.mem_kuratowskiPair hV 3 5 4))).ex)
    obtain ⟨n, hn, hNn, hnk⟩ := omegaSet_induction hV hP_reach ![A, N, fnApp hV idx N, idx]
      (fun ⟨_, h0⟩ ↦ ⟨N, hN, Or.inr rfl, (h0.resolve_left (not_setMem_emptySet hV _)) ▸
        (fnApp_mem_of_isMapInto hV hidx_map hN).1⟩)
      (fun j _ ih hsj ↦ by
        have hsjA : succSet hV j ∈ₛ A := hsj.1
        have hsj_lt : fnApp hV idx N ∈ₛ succSet hV j ∨ fnApp hV idx N = succSet hV j := hsj.2
        refine hsj_lt.elim (fun hlt' ↦ ?_) fun heq ↦
          ⟨N, hN, Or.inr rfl, heq ▸ (fnApp_mem_of_isMapInto hV hidx_map hN).1⟩
        have hjA := (mem_omegaSet_isTransitiveSet hV hAω).mem_trans hsjA
          ((setMem_succSet_iff hV).mpr (Or.inr rfl))
        have hjk : j ≠ k := fun h ↦ by
          have hsj' : succSet hV j ∈ₛ succSet hV k := hsjA
          rw [← h] at hsj'
          exact mem_omegaSet_notMem_self hV (h ▸ hAω) hsj'
        obtain ⟨n, hn, hNn, hnj⟩ := ih ⟨hjA, (setMem_succSet_iff hV).mp hlt'⟩
        have hnj' : kuratowskiPair hV n j ∈ₛ idx := hnj
        have hj_eq := fnApp_eq_of_mem hV (isMapInto_isFn hV hidx_map) hnj'
        have hsn_eq : fnApp hV idx (succSet hV n) = succSet hV j := (hidx_next n hn).elim
          (fun h1 ↦ (hjk (hj_eq.symm.trans h1.1)).elim)
          (fun h2 ↦ h2.2.trans (congrArg (succSet hV) hj_eq))
        exact ⟨succSet hV n, succSet_mem_omegaSet hV hn, Or.inl ((setMem_succSet_iff hV).mpr hNn),
          hsn_eq ▸ (fnApp_mem_of_isMapInto hV hidx_map (succSet_mem_omegaSet hV hn)).1⟩)
      k hk ⟨(setMem_succSet_iff hV).mpr (Or.inr rfl),
        (setMem_succSet_iff hV).mp (fnApp_mem_of_isMapInto hV hidx_map hN).2⟩
    have hn_eq := fnApp_eq_of_mem hV (isMapInto_isFn hV hidx_map) hnk
    have hsn := succSet_mem_omegaSet hV hn
    refine ⟨succSet hV n, hsn, Or.inl ((setMem_succSet_iff hV).mpr hNn), ?_⟩
    rw [hf_app (succSet hV n) hsn]
    exact (hidx_next n hn).elim (fun h ↦ by rw [h.2, hv0]) (fun h ↦ (h.1 hn_eq).elim)

/-- If a quasi-well-founded APG `g` has a parent for its root `p_g`, then `g ≅ Q_1`
(`main.tex:580`). -/
theorem isGraphIso_qNat_one_of_isQuasiWFGraph_of_hasParent {g : V}
    (hqwf : IsQuasiWFGraph hV g) (hp : HasParent hV g (graphPoint hV g)) :
    IsGraphIso hV g (qNat hV 1) := by
  have hg := hqwf.isAPG
  obtain ⟨u, hu, hed⟩ := (hasParent_iff hV).mp hp; obtain ⟨k, v, hp_path⟩ := hg.reachable hu
  obtain ⟨f, hf_inf, hf_ret⟩ := exists_periodic_cycle_infPath hV hed hp_path
  rcases hqwf with hwf | ⟨_, ⟨a, ⟨ha_v, ha_iso⟩, _⟩, hstab⟩
  · exact (hwf.2 ⟨f, hf_inf⟩).elim
  · obtain ⟨N, hN, hN_eq⟩ := hstab a ha_v ha_iso f hf_inf
    obtain ⟨n, hn, hNn, hfn⟩ := hf_ret N hN
    have ha_pt : a = graphPoint hV g := (hN_eq n hn hNn).symm.trans hfn
    rwa [ha_pt, descSubgraph_point hV hg] at ha_iso

end MostowskiCollapse

/-! ### 3. The Relation $\sim_{\mathrm{M}}'$ and Classes 1–3 -/

section SimMaxPrimeDefs

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- `g` has some descendant subgraph isomorphic to $G_\varnothing$. -/
def HasDescGEmpty (g : V) : Prop :=
  ∃ a : V, a ∈ₛ graphVert hV g ∧ IsGraphIso hV (descSubgraph hV g a) (gEmpty hV)

@[simp] theorem hasDescGEmpty_iff {g : V} : HasDescGEmpty hV g ↔
    ∃ a : V, a ∈ₛ graphVert hV g ∧ IsGraphIso hV (descSubgraph hV g a) (gEmpty hV) := Iff.rfl

/-- `g` has some descendant subgraph isomorphic to $Q_1$. -/
def HasDescQ1 (g : V) : Prop :=
  ∃ a : V, a ∈ₛ graphVert hV g ∧ IsGraphIso hV (descSubgraph hV g a) (qNat hV 1)

@[simp] theorem hasDescQ1_iff {g : V} : HasDescQ1 hV g ↔
    ∃ a : V, a ∈ₛ graphVert hV g ∧ IsGraphIso hV (descSubgraph hV g a) (qNat hV 1) := Iff.rfl

/-- Class 1 of Section 5: non-(extensional-and-quasi-WF) APGs with a $G_\varnothing$ descendant,
together with copies of $G_\varnothing$. -/
def InClass1 (g : V) : Prop :=
  IsAPG hV g ∧ ((¬ (IsGraphExt hV g ∧ IsQuasiWFGraph hV g) ∧ HasDescGEmpty hV g) ∨
    IsGraphIso hV g (gEmpty hV))

theorem inClass1_iff {g : V} : InClass1 hV g ↔ IsAPG hV g ∧
    ((¬ (IsGraphExt hV g ∧ IsQuasiWFGraph hV g) ∧ HasDescGEmpty hV g) ∨
      IsGraphIso hV g (gEmpty hV)) := Iff.rfl

/-- Class 2 of Section 5: non-(extensional-and-quasi-WF) APGs with no $G_\varnothing$ descendant
and a $Q_1$ descendant, together with copies of $Q_1$ and $Q_1^*$. -/
def InClass2 (g : V) : Prop :=
  IsAPG hV g ∧ ((¬ (IsGraphExt hV g ∧ IsQuasiWFGraph hV g) ∧ ¬ HasDescGEmpty hV g ∧
    HasDescQ1 hV g) ∨ IsGraphIso hV g (qNat hV 1) ∨ IsGraphIso hV g (rootExt hV (qNat hV 1)))

theorem inClass2_iff {g : V} : InClass2 hV g ↔ IsAPG hV g ∧
    ((¬ (IsGraphExt hV g ∧ IsQuasiWFGraph hV g) ∧ ¬ HasDescGEmpty hV g ∧ HasDescQ1 hV g) ∨
      IsGraphIso hV g (qNat hV 1) ∨ IsGraphIso hV g (rootExt hV (qNat hV 1))) := Iff.rfl

/-- Class 3 of Section 5: non-(extensional-and-quasi-WF) APGs with neither $G_\varnothing$ nor
$Q_1$ as a descendant subgraph. -/
def InClass3 (g : V) : Prop :=
  IsAPG hV g ∧ ¬ (IsGraphExt hV g ∧ IsQuasiWFGraph hV g) ∧
    ¬ HasDescGEmpty hV g ∧ ¬ HasDescQ1 hV g

theorem inClass3_iff {g : V} : InClass3 hV g ↔ IsAPG hV g ∧
    ¬ (IsGraphExt hV g ∧ IsQuasiWFGraph hV g) ∧ ¬ HasDescGEmpty hV g ∧ ¬ HasDescQ1 hV g := Iff.rfl

/-- Explicit regular graph relation $\sim_{\mathrm{M}}'$ from Theorem 11. -/
def simMaxPrimeRel (g₁ g₂ : V) : Prop :=
  IsAPG hV g₁ ∧ IsAPG hV g₂ ∧ (starIso hV g₁ g₂ ∨ (InClass1 hV g₁ ∧ InClass1 hV g₂) ∨
    (InClass2 hV g₁ ∧ InClass2 hV g₂) ∨ (InClass3 hV g₁ ∧ InClass3 hV g₂))

@[simp] theorem simMaxPrimeRel_iff {g₁ g₂ : V} : simMaxPrimeRel hV g₁ g₂ ↔
    IsAPG hV g₁ ∧ IsAPG hV g₂ ∧ (starIso hV g₁ g₂ ∨ (InClass1 hV g₁ ∧ InClass1 hV g₂) ∨
      (InClass2 hV g₁ ∧ InClass2 hV g₂) ∨ (InClass3 hV g₁ ∧ InClass3 hV g₂)) := Iff.rfl

end SimMaxPrimeDefs

section SimMaxPrimeFormulas

/-- Syntactic `Language.set.BoundedFormula` asserting `HasDescGEmpty hV (xs g)`. -/
def hasDescGEmptyB {n : ℕ} (g : Fin n) : Language.set.BoundedFormula Empty n :=
  (isDescVertB (eqGEmptyB 0) g.castSucc (Fin.last n)).ex

@[simp] theorem realize_hasDescGEmptyB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (g : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (hasDescGEmptyB g).Realize v xs ↔ HasDescGEmpty hV (xs g) := by
  simp only [hasDescGEmptyB, BoundedFormula.realize_ex, realize_isDescVertB hV (eqGEmptyB 0)
      (gEmpty hV) (fun x ↦ (realize_eqGEmptyB hV 0 Empty.elim ![x]).trans Iff.rfl),
    Fin.snoc_last, Fin.snoc_castSucc, hasDescGEmpty_iff]

/-- Syntactic `Language.set.BoundedFormula` asserting `HasDescQ1 hV (xs g)`. -/
def hasDescQ1B {n : ℕ} (g : Fin n) : Language.set.BoundedFormula Empty n :=
  (isDescVertB (eqQNatB 1 0) g.castSucc (Fin.last n)).ex

@[simp] theorem realize_hasDescQ1B {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (g : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (hasDescQ1B g).Realize v xs ↔ HasDescQ1 hV (xs g) := by
  simp only [hasDescQ1B, BoundedFormula.realize_ex, realize_isDescVertB hV (eqQNatB 1 0)
      (qNat hV 1) (fun x ↦ (realize_eqQNatB hV 1 0 Empty.elim ![x]).trans Iff.rfl),
    Fin.snoc_last, Fin.snoc_castSucc, hasDescQ1_iff]

private def notExtQWFB1 : Language.set.BoundedFormula Empty 1 :=
  (BoundedFormula.isGraphExtB (0 : Fin 1) ⊓ isQuasiWFGraphB 0).not

private def inClass1B1 : Language.set.BoundedFormula Empty 1 :=
  BoundedFormula.isAPGB (0 : Fin 1) ⊓ ((notExtQWFB1 ⊓ hasDescGEmptyB 0) ⊔
    BoundedFormula.letExistsB (eqGEmptyB (Fin.last 1))
      (BoundedFormula.isGraphIsoB (0 : Fin 1).castSucc (Fin.last 1)))

private def inClass2B1 : Language.set.BoundedFormula Empty 1 :=
  BoundedFormula.isAPGB (0 : Fin 1) ⊓ ((notExtQWFB1 ⊓ (hasDescGEmptyB 0).not ⊓ hasDescQ1B 0) ⊔
    (BoundedFormula.letExistsB (eqQNatB 1 (Fin.last 1))
        (BoundedFormula.isGraphIsoB (0 : Fin 1).castSucc (Fin.last 1)) ⊔
      BoundedFormula.letExistsB (eqQNatB 1 (Fin.last 1))
        (BoundedFormula.letExistsB (BoundedFormula.eqRootExtB (Fin.last 2) (Fin.last 1).castSucc)
          (BoundedFormula.isGraphIsoB (0 : Fin 1).castSucc.castSucc (Fin.last 2)))))

private def inClass3B1 : Language.set.BoundedFormula Empty 1 :=
  BoundedFormula.isAPGB (0 : Fin 1) ⊓ (notExtQWFB1 ⊓ (hasDescGEmptyB 0).not ⊓ (hasDescQ1B 0).not)

private lemma realize_inClass1B1 {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (v : Empty → V) (xs : Fin 1 → V) :
    inClass1B1.Realize v xs ↔ InClass1 hV (xs 0) := by
  simp only [inClass1B1, notExtQWFB1, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_not, BoundedFormula.realize_isAPGB hV,
    BoundedFormula.realize_isGraphExtB hV, realize_isQuasiWFGraphB hV, realize_hasDescGEmptyB hV,
    BoundedFormula.realize_letExistsB, realize_eqGEmptyB hV, BoundedFormula.realize_isGraphIsoB hV,
    Fin.snoc_last, Fin.snoc_castSucc, inClass1_iff]
  exact and_congr_right fun _ ↦ or_congr_right ⟨fun ⟨_, rfl, h⟩ ↦ h, fun h ↦ ⟨_, rfl, h⟩⟩

private lemma realize_inClass2B1 {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (v : Empty → V) (xs : Fin 1 → V) :
    inClass2B1.Realize v xs ↔ InClass2 hV (xs 0) := by
  simp only [inClass2B1, notExtQWFB1, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_not, BoundedFormula.realize_isAPGB hV,
    BoundedFormula.realize_isGraphExtB hV, realize_isQuasiWFGraphB hV, realize_hasDescGEmptyB hV,
    realize_hasDescQ1B hV, BoundedFormula.realize_letExistsB, realize_eqQNatB hV,
    BoundedFormula.realize_eqRootExtB hV, BoundedFormula.realize_isGraphIsoB hV,
    Fin.snoc_last, Fin.snoc_castSucc, inClass2_iff, and_assoc]
  exact and_congr_right fun _ ↦ or_congr_right (or_congr
    ⟨fun ⟨_, rfl, h⟩ ↦ h, fun h ↦ ⟨_, rfl, h⟩⟩
    ⟨fun ⟨_, rfl, _, rfl, h⟩ ↦ h, fun h ↦ ⟨_, rfl, _, rfl, h⟩⟩)

private lemma realize_inClass3B1 {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (v : Empty → V) (xs : Fin 1 → V) :
    inClass3B1.Realize v xs ↔ InClass3 hV (xs 0) := by
  simp only [inClass3B1, notExtQWFB1, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_isAPGB hV, BoundedFormula.realize_isGraphExtB hV,
    realize_isQuasiWFGraphB hV, realize_hasDescGEmptyB hV, realize_hasDescQ1B hV,
    inClass3_iff, and_assoc]

/-- Syntactic `Language.set.BoundedFormula` asserting `simMaxPrimeRel hV (xs g) (xs g')`. -/
def simMaxPrimeRelB {n : ℕ} (g g' : Fin n) : Language.set.BoundedFormula Empty n :=
  BoundedFormula.plug2
    (BoundedFormula.isAPGB (0 : Fin 2) ⊓ (BoundedFormula.isAPGB 1 ⊓ (BoundedFormula.starIsoB 0 1 ⊔
      ((BoundedFormula.plug1 inClass1B1 0 ⊓ BoundedFormula.plug1 inClass1B1 1) ⊔
        ((BoundedFormula.plug1 inClass2B1 0 ⊓ BoundedFormula.plug1 inClass2B1 1) ⊔
          (BoundedFormula.plug1 inClass3B1 0 ⊓ BoundedFormula.plug1 inClass3B1 1)))))) g g'

@[simp] theorem realize_simMaxPrimeRelB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (g g' : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (simMaxPrimeRelB g g').Realize v xs ↔ simMaxPrimeRel hV (xs g) (xs g') := by
  simp only [simMaxPrimeRelB, BoundedFormula.realize_plug2, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_isAPGB hV,
    BoundedFormula.realize_starIsoB hV, BoundedFormula.realize_plug1, realize_inClass1B1 hV,
    realize_inClass2B1 hV, realize_inClass3B1 hV, Matrix.cons_val_zero, Matrix.cons_val_one,
    simMaxPrimeRel_iff]

theorem UniformFODef.simMaxPrimeRel {n : ℕ} (g g' : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ simMaxPrimeRel hV (xs g) (xs g')) :=
  (UniformFODef.of_formula (simMaxPrimeRelB g g')).congr
    fun _ _ hV _ ↦ realize_simMaxPrimeRelB hV g g' _ _

theorem semGraphRel_simMaxPrimeRelB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) :
    semGraphRel hV (simMaxPrimeRelB (0 : Fin 2) 1) = simMaxPrimeRel hV :=
  funext fun x ↦ funext fun y ↦ propext
    ((semGraphRel_iff hV _).trans (realize_simMaxPrimeRelB hV 0 1 Empty.elim ![x, y]))

end SimMaxPrimeFormulas

section SimMaxPrimeProps

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

private lemma vert_singleton_of_isGraphIso_singleton {g h : V} (hiso : IsGraphIso hV g h)
    (hvert : graphVert hV h = singletonSet hV (graphPoint hV h)) :
    graphVert hV g = singletonSet hV (graphPoint hV g) := by
  obtain ⟨hg, _, _, hf⟩ := hiso; refine ext_of_model hV fun u ↦ ?_; rw [setMem_singletonSet_iff]
  refine ⟨fun hu ↦ ?_, fun hu ↦ hu ▸ hg.point_mem⟩
  have hfu := (fnApp_mem_of_isMapInto hV hf.1.isMapInto hu).2
  rw [hvert, setMem_singletonSet_iff] at hfu
  exact (isInjOn_iff_fnApp hV hf.1.isMapInto).mp hf.1.isInjOn u _ hu hg.point_mem
    (hfu.trans hf.2.1.symm)

theorem isGraphIso_qNat_one_imp_isRelSimExtOn {b g : V}
    (hiso : IsGraphIso hV g (qNat hV 1)) : IsRelSimExtOn hV b g :=
  isRelSimExtOn_of_vert_singleton hV hiso.isAPG_left
    (vert_singleton_of_isGraphIso_singleton hV hiso (by rw [graphVert_qNat_one, graphPoint_qNat]))

theorem isWFGraph_gEmpty : IsWFGraph hV (gEmpty hV) :=
  ⟨isAPG_gEmpty hV, fun ⟨_, hf⟩ ↦ not_setMem_emptySet hV _
    (graphEdge_gEmpty hV ▸ hf.2 (emptySet hV) (emptySet_mem_omegaSet hV))⟩

theorem isQuasiWFGraph_gEmpty : IsQuasiWFGraph hV (gEmpty hV) :=
  (isWFGraph_gEmpty hV).isQuasiWFGraph

theorem isGraphExt_qNat_one : IsGraphExt hV (qNat hV 1) :=
  (isGraphExt_iff hV).mpr ⟨isAPG_qNat hV (le_refl 1), fun _ _ ha hb _ ↦ by
    rw [graphVert_qNat_one, setMem_singletonSet_iff] at ha hb; exact ha.trans hb.symm⟩

theorem isQuasiWFGraph_qNat_one : IsQuasiWFGraph hV (qNat hV 1) := by
  have hq := isAPG_qNat hV (le_refl 1)
  refine Or.inr ⟨hq, ⟨emptySet hV, ⟨(graphVert_qNat_one hV).symm ▸
      (setMem_singletonSet_iff hV).mpr rfl, by
        rw [← graphPoint_qNat hV 1, descSubgraph_point hV hq]; exact isGraphIso_refl hV hq⟩,
      fun _ ⟨hb, _⟩ ↦ by rwa [graphVert_qNat_one, setMem_singletonSet_iff] at hb⟩,
    fun a ha _ _ hf ↦ by
      rw [graphVert_qNat_one, setMem_singletonSet_iff] at ha; subst ha
      exact ⟨emptySet hV, emptySet_mem_omegaSet hV, fun _ hn _ ↦ by
        have hm := (fnApp_mem_of_isMapInto hV hf.1 hn).2
        rwa [graphVert_qNat_one, setMem_singletonSet_iff] at hm⟩⟩

theorem not_hasDescGEmpty_qNat_one : ¬ HasDescGEmpty hV (qNat hV 1) := by
  rintro ⟨a, ha, hiso⟩; rw [graphVert_qNat_one, setMem_singletonSet_iff] at ha; subst ha
  rw [← graphPoint_qNat hV 1, descSubgraph_point hV (isAPG_qNat hV (le_refl 1))] at hiso
  exact not_isGraphIso_gEmpty_qNat hV (le_refl 1) (isGraphIso_symm hV hiso)

theorem not_hasDescGEmpty_rootExt_qNat_one : ¬ HasDescGEmpty hV (rootExt hV (qNat hV 1)) := by
  rintro ⟨a, ha, hiso⟩
  rcases descSubgraph_rootExt_qNat_mem hV (le_refl 1) ha with rfl | ⟨i, hi, rfl, hdesc⟩
  · rw [descSubgraph_point hV (isAPG_rootExt hV (isAPG_qNat hV (le_refl 1)))] at hiso
    exact not_isGraphIso_gEmpty_rootExt_qNat hV (le_refl 1) (isGraphIso_symm hV hiso)
  · obtain rfl : i = 0 := by omega
    rw [hdesc, natEmbed_zero, ← graphPoint_qNat hV 1,
      descSubgraph_point hV (isAPG_qNat hV (le_refl 1))] at hiso
    exact not_isGraphIso_gEmpty_qNat hV (le_refl 1) (isGraphIso_symm hV hiso)

theorem not_hasDescQ1_gEmpty : ¬ HasDescQ1 hV (gEmpty hV) := by
  rintro ⟨a, ha, hiso⟩; rw [graphVert_gEmpty, setMem_singletonSet_iff] at ha; subst ha
  rw [← graphPoint_gEmpty hV, descSubgraph_point hV (isAPG_gEmpty hV)] at hiso
  exact not_isGraphIso_gEmpty_qNat hV (le_refl 1) hiso

theorem hasDescQ1_rootExt_qNat_one : HasDescQ1 hV (rootExt hV (qNat hV 1)) := by
  have hp := hasParent_qNat_point hV (le_refl 1)
  have h0 : emptySet hV ∈ₛ graphVert hV (qNat hV 1) :=
    (graphVert_qNat_one hV).symm ▸ (setMem_singletonSet_iff hV).mpr rfl
  refine ⟨emptySet hV, by
      rw [rootExt_of_hasParent hV hp, graphVert_mkGraph, setMem_unionSet_iff]; exact Or.inl h0, ?_⟩
  rw [descSubgraph_rootExt_of_mem hV (isAPG_qNat hV (le_refl 1)) h0 hp, ← graphPoint_qNat hV 1,
    descSubgraph_point hV (isAPG_qNat hV (le_refl 1))]
  exact isGraphIso_refl hV (isAPG_qNat hV (le_refl 1))

omit [Language.set.Structure V] hV in
private lemma iff_of_symm_rel {R : V → V → Prop} (P : V → Prop)
    (hsym : ∀ {x y}, R x y → R y x) (h : ∀ {x y}, R x y → P x → P y) {x y} (r : R x y) :
    P x ↔ P y := ⟨h r, h (hsym r)⟩

private lemma hasDesc_of_isGraphIso {Q g g' : V} (hiso : IsGraphIso hV g g')
    (h : ∃ a : V, a ∈ₛ graphVert hV g ∧ IsGraphIso hV (descSubgraph hV g a) Q) :
    ∃ a' : V, a' ∈ₛ graphVert hV g' ∧ IsGraphIso hV (descSubgraph hV g' a') Q := by
  obtain ⟨hg, hg', f, hf⟩ := hiso; obtain ⟨a, ha, haQ⟩ := h
  exact ⟨fnApp hV f a, (fnApp_mem_of_isMapInto hV hf.1.isMapInto ha).2,
    isGraphIso_trans hV (isGraphIso_symm hV (isGraphIso_descSubgraph hV hg hg' hf ha)) haQ⟩

theorem hasDescGEmpty_iff_of_isGraphIso {g g' : V} (hiso : IsGraphIso hV g g') :
    HasDescGEmpty hV g ↔ HasDescGEmpty hV g' :=
  iff_of_symm_rel (HasDescGEmpty hV) (isGraphIso_symm hV) (hasDesc_of_isGraphIso hV) hiso

theorem hasDescQ1_iff_of_isGraphIso {g g' : V} (hiso : IsGraphIso hV g g') :
    HasDescQ1 hV g ↔ HasDescQ1 hV g' :=
  iff_of_symm_rel (HasDescQ1 hV) (isGraphIso_symm hV) (hasDesc_of_isGraphIso hV) hiso

private lemma not_ext_qwf_of_iso {x y : V} (hxy : IsGraphIso hV x y)
    (hn : ¬ (IsGraphExt hV x ∧ IsQuasiWFGraph hV x)) :
    ¬ (IsGraphExt hV y ∧ IsQuasiWFGraph hV y) := fun ⟨he, hq⟩ ↦ hn
  ⟨isGraphExt_of_isGraphIso hV hxy he, (isQuasiWFGraph_iff_of_isGraphIso hV hxy).mpr hq⟩

theorem inClass1_iff_of_isGraphIso {g g' : V} (hiso : IsGraphIso hV g g') :
    InClass1 hV g ↔ InClass1 hV g' :=
  iff_of_symm_rel (InClass1 hV) (isGraphIso_symm hV) (fun hxy ⟨_, hc⟩ ↦ ⟨hxy.isAPG_right, hc.imp
    (fun ⟨hn, hd⟩ ↦ ⟨not_ext_qwf_of_iso hV hxy hn, (hasDescGEmpty_iff_of_isGraphIso hV hxy).mp hd⟩)
    (fun hge ↦ isGraphIso_trans hV (isGraphIso_symm hV hxy) hge)⟩) hiso

theorem inClass2_iff_of_isGraphIso {g g' : V} (hiso : IsGraphIso hV g g') :
    InClass2 hV g ↔ InClass2 hV g' :=
  iff_of_symm_rel (InClass2 hV) (isGraphIso_symm hV) (fun hxy ⟨_, hc⟩ ↦ ⟨hxy.isAPG_right, hc.imp
    (fun ⟨hn, hne, hdq⟩ ↦ ⟨not_ext_qwf_of_iso hV hxy hn,
      mt (hasDescGEmpty_iff_of_isGraphIso hV hxy).mpr hne,
      (hasDescQ1_iff_of_isGraphIso hV hxy).mp hdq⟩)
    (Or.imp (isGraphIso_trans hV (isGraphIso_symm hV hxy))
      (isGraphIso_trans hV (isGraphIso_symm hV hxy)))⟩) hiso

theorem inClass3_iff_of_isGraphIso {g g' : V} (hiso : IsGraphIso hV g g') :
    InClass3 hV g ↔ InClass3 hV g' :=
  iff_of_symm_rel (InClass3 hV) (isGraphIso_symm hV) (fun hxy ⟨_, hn, hne, hnq⟩ ↦
    ⟨hxy.isAPG_right, not_ext_qwf_of_iso hV hxy hn,
      mt (hasDescGEmpty_iff_of_isGraphIso hV hxy).mpr hne,
      mt (hasDescQ1_iff_of_isGraphIso hV hxy).mpr hnq⟩) hiso

private lemma ext_qwf_of_iso_gEmpty {g : V} (h : IsGraphIso hV g (gEmpty hV)) :
    IsGraphExt hV g ∧ IsQuasiWFGraph hV g :=
  ⟨isGraphExt_of_isGraphIso hV h (isGraphExt_gEmpty hV),
    (isQuasiWFGraph_iff_of_isGraphIso hV h).mpr (isQuasiWFGraph_gEmpty hV)⟩

private lemma ext_qwf_of_iso_q1 {g : V} (h : IsGraphIso hV g (qNat hV 1)) :
    IsGraphExt hV g ∧ IsQuasiWFGraph hV g :=
  ⟨isGraphExt_of_isGraphIso hV h (isGraphExt_qNat_one hV),
    (isQuasiWFGraph_iff_of_isGraphIso hV h).mpr (isQuasiWFGraph_qNat_one hV)⟩

theorem not_inClass1_and_inClass2 {g : V} : ¬ (InClass1 hV g ∧ InClass2 hV g) := by
  rintro ⟨⟨_, hc1⟩, ⟨_, hc2⟩⟩
  rcases hc1 with ⟨_, hde⟩ | hge <;> rcases hc2 with ⟨hn, hnde, _⟩ | hq1 | hqs
  exacts [hnde hde, not_hasDescGEmpty_qNat_one hV ((hasDescGEmpty_iff_of_isGraphIso hV hq1).mp hde),
    not_hasDescGEmpty_rootExt_qNat_one hV ((hasDescGEmpty_iff_of_isGraphIso hV hqs).mp hde),
    hn (ext_qwf_of_iso_gEmpty hV hge),
    not_isGraphIso_gEmpty_qNat hV (le_refl 1) (isGraphIso_trans hV (isGraphIso_symm hV hge) hq1),
    not_isGraphIso_gEmpty_rootExt_qNat hV (le_refl 1)
      (isGraphIso_trans hV (isGraphIso_symm hV hge) hqs)]

theorem not_inClass1_and_inClass3 {g : V} : ¬ (InClass1 hV g ∧ InClass3 hV g) := by
  rintro ⟨⟨_, hc1⟩, ⟨_, hn, hnde, _⟩⟩
  exact hc1.elim (fun ⟨_, hde⟩ ↦ hnde hde) fun hge ↦ hn (ext_qwf_of_iso_gEmpty hV hge)

theorem not_inClass2_and_inClass3 {g : V} : ¬ (InClass2 hV g ∧ InClass3 hV g) := by
  rintro ⟨⟨_, hc2⟩, ⟨_, hn, _, hndq⟩⟩
  rcases hc2 with ⟨_, _, hdq⟩ | hq1 | hqs
  exacts [hndq hdq, hn (ext_qwf_of_iso_q1 hV hq1),
    hndq ((hasDescQ1_iff_of_isGraphIso hV hqs).mpr (hasDescQ1_rootExt_qNat_one hV))]

theorem not_isGraphExt_rootExt_of_hasParent {g : V} (hg : IsAPG hV g)
    (hp : HasParent hV g (graphPoint hV g)) : ¬ IsGraphExt hV (rootExt hV g) := fun hext ↦ by
  have hpg_v : graphPoint hV g ∈ₛ graphVert hV (rootExt hV g) := by
    rw [rootExt_of_hasParent hV hp, graphVert_mkGraph, setMem_unionSet_iff]
    exact Or.inl hg.point_mem
  have heq := hext.2 _ _ (isAPG_rootExt hV hg).point_mem hpg_v ((graphChildren_rootExt_point hV hg
    hp).trans (graphChildren_rootExt_vert hV hg hp hg.point_mem).symm)
  rw [rootExt_of_hasParent hV hp, graphPoint_mkGraph] at heq
  exact freshElem_not_setMem hV (graphVert hV g) (heq ▸ hg.point_mem)

private lemma not_isGraphIso_rootExt_singleton {g h : V} (hg : IsAPG hV g)
    (hp : HasParent hV g (graphPoint hV g))
    (hvert : graphVert hV h = singletonSet hV (graphPoint hV h)) :
    ¬ IsGraphIso hV (rootExt hV g) h := fun hiso ↦ by
  have hpg : graphPoint hV g ∈ₛ graphVert hV (rootExt hV g) := by
    rw [rootExt_of_hasParent hV hp, graphVert_mkGraph, setMem_unionSet_iff]
    exact Or.inl hg.point_mem
  rw [vert_singleton_of_isGraphIso_singleton hV hiso hvert, setMem_singletonSet_iff,
    rootExt_of_hasParent hV hp, graphPoint_mkGraph] at hpg
  exact freshElem_not_setMem hV (graphVert hV g) (hpg ▸ hg.point_mem)

theorem isGraphIso_gEmpty_of_starIso {g : V} (hstar : starIso hV g (gEmpty hV)) :
    IsGraphIso hV g (gEmpty hV) := by
  obtain ⟨hg, _, hiso⟩ := hstar
  rw [rootExt_of_not_hasParent hV ((hasParentlessPoint_iff hV).mp (hasParentlessPoint_gEmpty hV))]
    at hiso
  by_cases hp : HasParent hV g (graphPoint hV g)
  · exact (not_isGraphIso_rootExt_singleton hV hg hp
      (by rw [graphVert_gEmpty, graphPoint_gEmpty]) hiso).elim
  · rwa [rootExt_of_not_hasParent hV hp] at hiso

theorem isGraphIso_of_starIso_of_isGraphExt_of_isQuasiWFGraph {g g' : V}
    (hext : IsGraphExt hV g) (hqwf : IsQuasiWFGraph hV g)
    (hnq : ¬ IsGraphIso hV g (qNat hV 1)) (hstar : starIso hV g g') : IsGraphIso hV g g' := by
  have hnp : ¬ HasParent hV g (graphPoint hV g) := fun hp ↦
    hnq (isGraphIso_qNat_one_of_isQuasiWFGraph_of_hasParent hV hqwf hp)
  have hiso := hstar.2.2; rw [rootExt_of_not_hasParent hV hnp] at hiso
  have hnp' : ¬ HasParent hV g' (graphPoint hV g') := fun hp' ↦
    not_isGraphExt_rootExt_of_hasParent hV hstar.2.1 hp'
      (isGraphExt_of_isGraphIso hV (isGraphIso_symm hV hiso) hext)
  rwa [rootExt_of_not_hasParent hV hnp'] at hiso

private lemma hasDesc_rootExt_iff_of_not_iso {Q g : V} (hg : IsAPG hV g)
    (hnot : HasParent hV g (graphPoint hV g) → ¬ IsGraphIso hV (rootExt hV g) Q) :
    (∃ a : V, a ∈ₛ graphVert hV (rootExt hV g) ∧
        IsGraphIso hV (descSubgraph hV (rootExt hV g) a) Q) ↔
      (∃ a : V, a ∈ₛ graphVert hV g ∧ IsGraphIso hV (descSubgraph hV g a) Q) := by
  by_cases hp : HasParent hV g (graphPoint hV g)
  · refine ⟨?_, fun ⟨a, ha, haQ⟩ ↦ ⟨a, by
        rw [rootExt_of_hasParent hV hp, graphVert_mkGraph, setMem_unionSet_iff]; exact Or.inl ha,
      (descSubgraph_rootExt_of_mem hV hg ha hp).symm ▸ haQ⟩⟩
    rintro ⟨a, ha, haQ⟩; rw [rootExt_of_hasParent hV hp, graphVert_mkGraph, setMem_unionSet_iff,
      setMem_singletonSet_iff] at ha
    rcases ha with hag | rfl
    · exact ⟨a, hag, descSubgraph_rootExt_of_mem hV hg hag hp ▸ haQ⟩
    · have hpt : freshElem hV (graphVert hV g) = graphPoint hV (rootExt hV g) := by
        rw [rootExt_of_hasParent hV hp, graphPoint_mkGraph]
      rw [hpt, descSubgraph_point hV (isAPG_rootExt hV hg)] at haQ; exact (hnot hp haQ).elim
  · rw [rootExt_of_not_hasParent hV hp]

theorem hasDescGEmpty_rootExt_iff {g : V} (hg : IsAPG hV g) :
    HasDescGEmpty hV (rootExt hV g) ↔ HasDescGEmpty hV g :=
  hasDesc_rootExt_iff_of_not_iso hV hg fun hp ↦
    not_isGraphIso_rootExt_singleton hV hg hp (by rw [graphVert_gEmpty, graphPoint_gEmpty])

theorem hasDescQ1_rootExt_iff {g : V} (hg : IsAPG hV g) :
    HasDescQ1 hV (rootExt hV g) ↔ HasDescQ1 hV g :=
  hasDesc_rootExt_iff_of_not_iso hV hg fun _ hiso ↦
    not_hasParentlessPoint_qNat hV (le_refl 1)
      ((hasParentlessPoint_iff_of_isGraphIso hV hiso).mp (hasParentlessPoint_rootExt hV hg))

theorem hasDescGEmpty_iff_of_starIso {g g' : V} (hstar : starIso hV g g') :
    HasDescGEmpty hV g ↔ HasDescGEmpty hV g' :=
  (hasDescGEmpty_rootExt_iff hV hstar.1).symm.trans
    ((hasDescGEmpty_iff_of_isGraphIso hV hstar.2.2).trans (hasDescGEmpty_rootExt_iff hV hstar.2.1))

theorem hasDescQ1_iff_of_starIso {g g' : V} (hstar : starIso hV g g') :
    HasDescQ1 hV g ↔ HasDescQ1 hV g' :=
  (hasDescQ1_rootExt_iff hV hstar.1).symm.trans
    ((hasDescQ1_iff_of_isGraphIso hV hstar.2.2).trans (hasDescQ1_rootExt_iff hV hstar.2.1))

private lemma not_ext_qwf_of_starIso {x y : V} (hxy : starIso hV x y)
    (hn : ¬ (IsGraphExt hV x ∧ IsQuasiWFGraph hV x)) (hnq : ¬ IsGraphIso hV y (qNat hV 1)) :
    ¬ (IsGraphExt hV y ∧ IsQuasiWFGraph hV y) := fun ⟨he', hqw'⟩ ↦ hn <| by
  have hyx := isGraphIso_of_starIso_of_isGraphExt_of_isQuasiWFGraph hV he' hqw' hnq
    ((isRegularGraphRel_starIso hV).symm hxy)
  exact ⟨isGraphExt_of_isGraphIso hV (isGraphIso_symm hV hyx) he',
    (isQuasiWFGraph_iff_of_isGraphIso hV hyx).mp hqw'⟩

theorem inClass1_iff_of_starIso {g g' : V} (hstar : starIso hV g g') :
    InClass1 hV g ↔ InClass1 hV g' :=
  iff_of_symm_rel (InClass1 hV) (isRegularGraphRel_starIso hV).symm (fun {_ _} hxy ⟨_, hc⟩ ↦
    ⟨hxy.2.1, hc.imp (fun ⟨hn, hde⟩ ↦ let hde' := (hasDescGEmpty_iff_of_starIso hV hxy).mp hde
      ⟨not_ext_qwf_of_starIso hV hxy hn fun hq ↦ not_hasDescGEmpty_qNat_one hV
        ((hasDescGEmpty_iff_of_isGraphIso hV hq).mp hde'), hde'⟩)
      fun hge ↦ isGraphIso_gEmpty_of_starIso hV ((isRegularGraphRel_starIso hV).trans
        ((isRegularGraphRel_starIso hV).symm hxy)
        ((isRegularGraphRel_starIso hV).of_isGraphIso hge))⟩) hstar

theorem inClass2_iff_of_starIso {g g' : V} (hstar : starIso hV g g') :
    InClass2 hV g ↔ InClass2 hV g' :=
  iff_of_symm_rel (InClass2 hV) (isRegularGraphRel_starIso hV).symm (fun {_ y} hxy ⟨_, hc⟩ ↦
    ⟨hxy.2.1, by
      have hst := isRegularGraphRel_starIso hV
      rcases hc with ⟨hn, hnde, hdq⟩ | hq1 | hqs
      · by_cases hq' : IsGraphIso hV y (qNat hV 1)
        · exact Or.inr (Or.inl hq')
        · exact Or.inl ⟨not_ext_qwf_of_starIso hV hxy hn hq',
            mt (hasDescGEmpty_iff_of_starIso hV hxy).mpr hnde,
            (hasDescQ1_iff_of_starIso hV hxy).mp hdq⟩
      · exact Or.inr ((starIso_qNat_mem_iff hV (le_refl 1)).mp
          (hst.trans (hst.symm hxy) (hst.of_isGraphIso hq1)))
      · exact Or.inr ((starIso_qNat_mem_iff hV (le_refl 1)).mp (hst.trans (hst.symm hxy)
          (hst.trans (hst.of_isGraphIso hqs)
            (hst.symm (hst.of_approxRel (approxRel_rootExt hV (isAPG_qNat hV (le_refl 1))))))))⟩)
    hstar

theorem inClass3_iff_of_starIso {g g' : V} (hstar : starIso hV g g') :
    InClass3 hV g ↔ InClass3 hV g' :=
  iff_of_symm_rel (InClass3 hV) (isRegularGraphRel_starIso hV).symm
    (fun {_ y} hxy ⟨_, hn, hnde, hndq⟩ ↦
      let hndq' := mt (hasDescQ1_iff_of_starIso hV hxy).mpr hndq
      ⟨hxy.2.1, not_ext_qwf_of_starIso hV hxy hn fun hq ↦ hndq'
          ⟨graphPoint hV y, hxy.2.1.point_mem, by rw [descSubgraph_point hV hxy.2.1]; exact hq⟩,
        mt (hasDescGEmpty_iff_of_starIso hV hxy).mpr hnde, hndq'⟩) hstar

/-- $\sim_{\mathrm{M}}'$ is a regular graph relation (Theorem 11, Section 5). -/
theorem isRegularGraphRel_simMaxPrimeRel : IsRegularGraphRel hV (simMaxPrimeRel hV) := by
  have hst := isRegularGraphRel_starIso hV
  refine ⟨fun _ _ h ↦ ⟨h.1, h.2.1⟩, fun g hg ↦ ⟨hg, hg, Or.inl (hst.refl hg)⟩,
    fun _ _ ⟨hg, hg', h⟩ ↦ ⟨hg', hg, h.elim (fun s ↦ Or.inl (hst.symm s))
      (fun r ↦ Or.inr (r.imp And.symm (Or.imp And.symm And.symm)))⟩,
    fun g₁ _ g₃ ⟨hg₁, _, h₁₂⟩ ⟨_, hg₃, h₂₃⟩ ↦ ⟨hg₁, hg₃, ?_⟩,
    fun _ _ hap ↦ ⟨hap.1, hap.2.1, Or.inl (hst.of_approxRel hap)⟩,
    fun _ _ hiso ↦ ⟨hiso.isAPG_left, hiso.isAPG_right, Or.inl (hst.of_isGraphIso hiso)⟩⟩
  rcases h₁₂ with s12 | ⟨a1, b1⟩ | ⟨a2, b2⟩ | ⟨a3, b3⟩ <;>
    rcases h₂₃ with s23 | ⟨c1, d1⟩ | ⟨c2, d2⟩ | ⟨c3, d3⟩
  exacts [Or.inl (hst.trans s12 s23), Or.inr (Or.inl ⟨(inClass1_iff_of_starIso hV s12).mpr c1, d1⟩),
    Or.inr (Or.inr (Or.inl ⟨(inClass2_iff_of_starIso hV s12).mpr c2, d2⟩)),
    Or.inr (Or.inr (Or.inr ⟨(inClass3_iff_of_starIso hV s12).mpr c3, d3⟩)),
    Or.inr (Or.inl ⟨a1, (inClass1_iff_of_starIso hV s23).mp b1⟩), Or.inr (Or.inl ⟨a1, d1⟩),
    (not_inClass1_and_inClass2 hV ⟨b1, c2⟩).elim, (not_inClass1_and_inClass3 hV ⟨b1, c3⟩).elim,
    Or.inr (Or.inr (Or.inl ⟨a2, (inClass2_iff_of_starIso hV s23).mp b2⟩)),
    (not_inClass1_and_inClass2 hV ⟨c1, b2⟩).elim, Or.inr (Or.inr (Or.inl ⟨a2, d2⟩)),
    (not_inClass2_and_inClass3 hV ⟨b2, c3⟩).elim,
    Or.inr (Or.inr (Or.inr ⟨a3, (inClass3_iff_of_starIso hV s23).mp b3⟩)),
    (not_inClass1_and_inClass3 hV ⟨c1, b3⟩).elim, (not_inClass2_and_inClass3 hV ⟨c2, b3⟩).elim,
    Or.inr (Or.inr (Or.inr ⟨a3, d3⟩))]

/-- Class 3 helper: if an APG `g` has no $G_\varnothing$ or $Q_1$ descendant, then every vertex
has a child, every `g[v]` lies in Class 3 (and is non-WF), and `g` has at least two vertices. -/
theorem inClass3_descSubgraph_of_no_gEmpty_q1 {g : V} (hg : IsAPG hV g)
    (hne : ¬ HasDescGEmpty hV g) (hnq : ¬ HasDescQ1 hV g) :
    InClass3 hV g ∧ (∀ v : V, v ∈ₛ graphVert hV g →
        ¬ IsWFGraph hV (descSubgraph hV g v) ∧ InClass3 hV (descSubgraph hV g v)) ∧
      ∃ c : V, c ∈ₛ graphVert hV g ∧ c ≠ graphPoint hV g := by
  have hchild : ∀ v : V, v ∈ₛ graphVert hV g →
      ∃ w : V, w ∈ₛ graphVert hV g ∧ kuratowskiPair hV v w ∈ₛ graphEdge hV g := fun v hv ↦ by
    by_contra hno; push Not at hno
    have hv_sub := (setMem_graphVert_descSubgraph_iff hV).mpr ⟨hv, reachableInGraph_self hV hv⟩
    exact hne ⟨v, hv, isGraphIso_gEmpty_of_children_empty hV
      (isAPG_descSubgraph hV hg.isDirectedGraph hv) (ext_of_model hV fun w ↦ by
        rw [graphPoint_descSubgraph, graphChildren_descSubgraph hV hv_sub, setMem_graphChildren_iff]
        exact ⟨fun ⟨hw, hed⟩ ↦ (hno w hw hed).elim, fun hw ↦ (not_setMem_emptySet hV w hw).elim⟩)⟩
  have hsub : ∀ v : V, v ∈ₛ graphVert hV g →
      ¬ IsWFGraph hV (descSubgraph hV g v) ∧ InClass3 hV (descSubgraph hV g v) := fun v hv ↦ by
    have hv_sub := (setMem_graphVert_descSubgraph_iff hV).mpr ⟨hv, reachableInGraph_self hV hv⟩
    obtain ⟨f, hf_map, _, hf_step⟩ := exists_omega_chain_of_total hV hv_sub fun x hx ↦ by
      obtain ⟨y, hy_g, hed⟩ := hchild x ((setMem_graphVert_descSubgraph_iff hV).mp hx).1
      have hy_sub := (setMem_graphVert_descSubgraph_iff hV).mpr ⟨hy_g,
        reachableInGraph_step hV ((setMem_graphVert_descSubgraph_iff hV).mp hx).2 hy_g hed⟩
      exact ⟨y, hy_sub, (kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mpr ⟨hed, hx, hy_sub⟩⟩
    have hnwf : ¬ IsWFGraph hV (descSubgraph hV g v) := fun hwf ↦ hwf.2 ⟨f, hf_map, hf_step⟩
    have hnde : ¬ HasDescGEmpty hV (descSubgraph hV g v) := fun ⟨a, ha, hiso⟩ ↦ hne ⟨a,
      ((setMem_graphVert_descSubgraph_iff hV).mp ha).1,
      descSubgraph_descSubgraph hV hg.isDirectedGraph hv ha ▸ hiso⟩
    have hndq : ¬ HasDescQ1 hV (descSubgraph hV g v) := fun ⟨a, ha, hiso⟩ ↦ hnq ⟨a,
      ((setMem_graphVert_descSubgraph_iff hV).mp ha).1,
      descSubgraph_descSubgraph hV hg.isDirectedGraph hv ha ▸ hiso⟩
    exact ⟨hnwf, isAPG_descSubgraph hV hg.isDirectedGraph hv, fun ⟨_, hqw⟩ ↦ hqw.elim hnwf
      fun ⟨_, ⟨a, ⟨ha, hiso⟩, _⟩, _⟩ ↦ hndq ⟨a, ha, hiso⟩, hnde, hndq⟩
  refine ⟨by simpa only [descSubgraph_point hV hg] using (hsub _ hg.point_mem).2, hsub, ?_⟩
  by_contra hno; push Not at hno
  have hvert : graphVert hV g = singletonSet hV (graphPoint hV g) := ext_of_model hV fun u ↦ by
    rw [setMem_singletonSet_iff]; exact ⟨hno u, fun h ↦ h ▸ hg.point_mem⟩
  obtain ⟨w, hw, hed⟩ := hchild (graphPoint hV g) hg.point_mem; rw [hno w hw] at hed
  exact hnq ⟨graphPoint hV g, hg.point_mem, by
    rw [descSubgraph_point hV hg]; exact isGraphIso_qNat_one_of_vert_singleton_loop hV hg hvert hed⟩

end SimMaxPrimeProps

/-! ### 4. Partial Directions of Theorem 11 (`main.tex:576–602`) -/

section Theorem11Section

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

theorem infPath_trapped_at_q1 {g q f m : V} (_hg : IsAPG hV g)
    (hq_v : q ∈ₛ graphVert hV g) (hq_iso : IsGraphIso hV (descSubgraph hV g q) (qNat hV 1))
    (hf : IsInfGraphPath hV g f) (hm : m ∈ₛ omegaSet hV) (hfm : fnApp hV f m = q) :
    ∀ n : V, n ∈ₛ omegaSet hV → (m ∈ₛ n ∨ m = n) → fnApp hV f n = q := by
  have hq_vert : graphVert hV (descSubgraph hV g q) = singletonSet hV q := by
    simpa only [graphPoint_descSubgraph] using vert_singleton_of_isGraphIso_singleton hV hq_iso
      (by rw [graphVert_qNat_one, graphPoint_qNat])
  have hP : FODefOn V (fun xs : Fin 4 → V ↦ (xs 2 ∈ₛ xs 3 ∨ xs 2 = xs 3) →
      kuratowskiPair hV (xs 3) (xs 1) ∈ₛ xs 0) :=
    ((FODefOn.of_mem 2 3).or (FODefOn.of_eq 2 3)).imp (FODefOn.mem_kuratowskiPair hV 0 3 1)
  have hind : ∀ n : V, n ∈ₛ omegaSet hV → (m ∈ₛ n ∨ m = n) → kuratowskiPair hV n q ∈ₛ f :=
    omegaSet_induction hV hP ![f, q, m]
      (fun h0 ↦ (h0.resolve_left (not_setMem_emptySet hV _)) ▸ hfm ▸
        (fnApp_mem_of_isMapInto hV hf.1 hm).1)
      fun k hk ih hsk ↦ hsk.elim (fun hlt ↦ by
        have hk_mem : kuratowskiPair hV k q ∈ₛ f := ih ((setMem_succSet_iff hV).mp hlt)
        have hfk := fnApp_eq_of_mem hV (isMapInto_isFn hV hf.1) hk_mem
        have hsk_v := (fnApp_mem_of_isMapInto hV hf.1 (succSet_mem_omegaSet hV hk)).2
        have hsk_sub : fnApp hV f (succSet hV k) ∈ₛ graphVert hV (descSubgraph hV g q) :=
          (setMem_graphVert_descSubgraph_iff hV).mpr
            ⟨hsk_v, reachableInGraph_of_edge hV hq_v hsk_v (hfk ▸ hf.2 k hk)⟩
        rw [hq_vert, setMem_singletonSet_iff] at hsk_sub
        exact hsk_sub ▸ (fnApp_mem_of_isMapInto hV hf.1 (succSet_mem_omegaSet hV hk)).1)
        fun heq ↦ heq ▸ hfm ▸ (fnApp_mem_of_isMapInto hV hf.1 hm).1
  exact fun n hn hmn ↦ fnApp_eq_of_mem hV (isMapInto_isFn hV hf.1) (hind n hn hmn)

private lemma exists_desc_simMaxPrimeRel_of_not_ext_qwf {x : V} (hx : IsAPG hV x)
    (hn : ¬ (IsGraphExt hV x ∧ IsQuasiWFGraph hV x)) (hnwf : ¬ IsWFGraph hV x)
    (hnoq : ¬ IsGraphIso hV x (qNat hV 1)) :
    ∃ c : V, c ∈ₛ graphVert hV x ∧ c ≠ graphPoint hV x ∧
      simMaxPrimeRel hV x (descSubgraph hV x c) := by
  by_cases hde : HasDescGEmpty hV x
  · have ⟨c, hc, hci⟩ := hde
    refine ⟨c, hc, fun heq ↦ hnwf ?_, hx, hci.isAPG_left, Or.inr (Or.inl
      ⟨⟨hx, Or.inl ⟨hn, hde⟩⟩, hci.isAPG_left, Or.inr hci⟩)⟩
    rw [heq, descSubgraph_point hV hx] at hci
    exact (isWFGraph_iff_of_isGraphIso hV hci).mpr (isWFGraph_gEmpty hV)
  · by_cases hdq : HasDescQ1 hV x
    · have ⟨c, hc, hci⟩ := hdq
      refine ⟨c, hc, fun heq ↦ hnoq ?_, hx, hci.isAPG_left, Or.inr (Or.inr (Or.inl
        ⟨⟨hx, Or.inl ⟨hn, hde, hdq⟩⟩, hci.isAPG_left, Or.inr (Or.inl hci)⟩))⟩
      rwa [heq, descSubgraph_point hV hx] at hci
    · obtain ⟨hc3, hsub3, c, hc, hne⟩ := inClass3_descSubgraph_of_no_gEmpty_q1 hV hx hde hdq
      exact ⟨c, hc, hne, hx, (hsub3 c hc).2.1, Or.inr (Or.inr (Or.inr ⟨hc3, (hsub3 c hc).2⟩))⟩

/-- If an APG `g` has a parentless point and is not quasi-well-founded, then there exist distinct
non-root vertices `b ≠ c` in `g` with `g[b] ∼_M' g[c]`. -/
theorem exists_nonroot_simMaxPrimeRel_of_hasParentlessPoint_of_not_isQuasiWFGraph {g : V}
    (hg : IsAPG hV g) (hpp : HasParentlessPoint hV g) (hnqw : ¬ IsQuasiWFGraph hV g) :
    ∃ b c : V, b ∈ₛ graphVert hV g ∧ b ≠ graphPoint hV g ∧ c ∈ₛ graphVert hV g ∧
      c ≠ graphPoint hV g ∧ b ≠ c ∧
      simMaxPrimeRel hV (descSubgraph hV g b) (descSubgraph hV g c) := by
  have hne_pt : ∀ q : V, q ∈ₛ graphVert hV g →
      IsGraphIso hV (descSubgraph hV g q) (qNat hV 1) → q ≠ graphPoint hV g :=
    fun q _ hi heq ↦ not_hasParentlessPoint_qNat hV (le_refl 1)
      ((hasParentlessPoint_iff_of_isGraphIso hV (by
        rwa [heq, descSubgraph_point hV hg] at hi)).mp hpp)
  by_cases htwo : ∃ q₁ q₂ : V, q₁ ∈ₛ graphVert hV g ∧ q₂ ∈ₛ graphVert hV g ∧ q₁ ≠ q₂ ∧
      IsGraphIso hV (descSubgraph hV g q₁) (qNat hV 1) ∧
      IsGraphIso hV (descSubgraph hV g q₂) (qNat hV 1)
  · obtain ⟨q₁, q₂, h1v, h2v, hne, h1i, h2i⟩ := htwo
    exact ⟨q₁, q₂, h1v, hne_pt q₁ h1v h1i, h2v, hne_pt q₂ h2v h2i, hne,
      (isRegularGraphRel_simMaxPrimeRel hV).of_isGraphIso
        (isGraphIso_trans hV h1i (isGraphIso_symm hV h2i))⟩
  · have ⟨f, hf, hf_no⟩ : ∃ f : V, IsInfGraphPath hV g f ∧ ∀ n : V, n ∈ₛ omegaSet hV →
        ¬ IsGraphIso hV (descSubgraph hV g (fnApp hV f n)) (qNat hV 1) := by
      by_cases hq : ∃ q : V, q ∈ₛ graphVert hV g ∧ IsGraphIso hV (descSubgraph hV g q) (qNat hV 1)
      · obtain ⟨q, hqv, hqi⟩ := hq
        have huniq : ∀ b : V, b ∈ₛ graphVert hV g ∧
            IsGraphIso hV (descSubgraph hV g b) (qNat hV 1) → b = q := fun b ⟨hbv, hbi⟩ ↦
          by_contra fun hne ↦ htwo ⟨b, q, hbv, hqv, hne, hbi, hqi⟩
        have hnstab : ∃ f : V, IsInfGraphPath hV g f ∧ ¬ ∃ N : V, N ∈ₛ omegaSet hV ∧
            ∀ n : V, n ∈ₛ omegaSet hV → (N ∈ₛ n ∨ N = n) → fnApp hV f n = q :=
          by_contra fun hno ↦ by
            push Not at hno
            exact hnqw (Or.inr ⟨hg, ⟨q, ⟨hqv, hqi⟩, huniq⟩,
              fun a ha hai f hf ↦ (huniq a ⟨ha, hai⟩) ▸ hno f hf⟩)
        obtain ⟨f, hf, hnf⟩ := hnstab
        exact ⟨f, hf, fun n hn hi ↦ hnf ⟨n, hn, infPath_trapped_at_q1 hV hg hqv hqi hf hn
          (huniq _ ⟨(fnApp_mem_of_isMapInto hV hf.1 hn).2, hi⟩)⟩⟩
      · obtain ⟨f₀, hf₀⟩ : ∃ f : V, IsInfGraphPath hV g f :=
          by_contra fun hno ↦ hnqw (IsWFGraph.isQuasiWFGraph ⟨hg, hno⟩)
        exact ⟨f₀, hf₀, fun n hn hi ↦ hq ⟨_, (fnApp_mem_of_isMapInto hV hf₀.1 hn).2, hi⟩⟩
    obtain ⟨hv₁, hv₁_ne, f', hf', hf'_app⟩ :=
      isInfGraphPath_shift_descSubgraph hV hg.isDirectedGraph hpp hf
    let b := fnApp hV f (succSet hV (emptySet hV)); let gb := descSubgraph hV g b
    have hgb := isAPG_descSubgraph hV hg.isDirectedGraph hv₁
    have hnwf_b : ¬ IsWFGraph hV gb := fun hwf ↦ hwf.2 ⟨f', hf'⟩
    have hnqw_b : ¬ IsQuasiWFGraph hV gb := fun hqw ↦ hqw.elim hnwf_b
      fun ⟨_, ⟨a, ⟨ha_sub, ha_iso⟩, _⟩, hstab⟩ ↦ by
        obtain ⟨N, hN, hN_eq⟩ := hstab a ha_sub ha_iso f' hf'
        have hfn := (hf'_app N hN).symm.trans (hN_eq N hN (Or.inr rfl))
        rw [descSubgraph_descSubgraph hV hg.isDirectedGraph hv₁ ha_sub] at ha_iso
        exact hf_no (succSet hV N) (succSet_mem_omegaSet hV hN) (hfn.symm ▸ ha_iso)
    obtain ⟨c, hc_sub, hc_ne_b, hsim⟩ := exists_desc_simMaxPrimeRel_of_not_ext_qwf hV hgb
      (fun h ↦ hnqw_b h.2) hnwf_b fun hi ↦
        hf_no _ (succSet_mem_omegaSet hV (emptySet_mem_omegaSet hV)) hi
    rw [graphPoint_descSubgraph] at hc_ne_b
    rw [descSubgraph_descSubgraph hV hg.isDirectedGraph hv₁ hc_sub] at hsim
    exact ⟨b, c, hv₁, hv₁_ne, ((setMem_graphVert_descSubgraph_iff hV).mp hc_sub).1,
      fun heq ↦ not_point_mem_descSubgraph hV hpp hv₁_ne (heq ▸ hc_sub), hc_ne_b.symm, hsim⟩

theorem isQuasiWFGraph_of_hasParentlessPoint_of_isQuasiSimExt_simMaxPrimeRel {g : V}
    (hpp : HasParentlessPoint hV g) (hq : IsQuasiSimExt hV (simMaxPrimeRel hV) g) :
    IsQuasiWFGraph hV g := by_contra fun hnqw ↦
  let ⟨b, c, hb, hbne, hc, hcne, hbc, hsim⟩ :=
    exists_nonroot_simMaxPrimeRel_of_hasParentlessPoint_of_not_isQuasiWFGraph hV hq.1 hpp hnqw
  hbc (hq.2 b c hb hbne hc hcne hsim)

/-- **Theorem 11 `(III) → (II)`**: every $\sim_{\mathrm{M}}'$-extensional APG is extensional
and quasi-well-founded. -/
theorem isGraphExt_and_isQuasiWFGraph_of_isGraphSimExt_simMaxPrimeRel {g : V}
    (hext : IsGraphSimExt hV (simMaxPrimeRel hV) g) :
    IsGraphExt hV g ∧ IsQuasiWFGraph hV g := by
  refine ⟨isGraphExt_of_isGraphSimExt hV (isRegularGraphRel_simMaxPrimeRel hV) hext,
    by_contra fun hnqw ↦ ?_⟩
  have hg := hext.1
  obtain ⟨c, hc, hc_ne, hsim⟩ := exists_desc_simMaxPrimeRel_of_not_ext_qwf hV hg
    (fun h ↦ hnqw h.2) (fun hwf ↦ hnqw hwf.isQuasiWFGraph)
    (fun hq ↦ hnqw ((isQuasiWFGraph_iff_of_isGraphIso hV hq).mpr (isQuasiWFGraph_qNat_one hV)))
  conv_lhs at hsim => rw [← descSubgraph_point hV hg]
  exact hc_ne.symm (hext.2 _ c hg.point_mem hc hsim)

private lemma nonroot_approx_pair_of_not_isGraphExt {z : V} (hpp : HasParentlessPoint hV z)
    (hns : ¬ IsStarGraph hV z) (hne : ¬ IsGraphExt hV z) (hz : IsAPG hV z) :
    ∃ d₁ d₂ : V, d₁ ∈ₛ graphVert hV z ∧ d₁ ≠ graphPoint hV z ∧
      d₂ ∈ₛ graphVert hV z ∧ d₂ ≠ graphPoint hV z ∧ d₁ ≠ d₂ ∧
      approxRel hV (descSubgraph hV z d₁) (descSubgraph hV z d₂) := by
  by_contra hno; push Not at hno
  refine hne ((isGraphExt_iff_approxExt hV).mpr
    ⟨hz, fun d₁ d₂ hd₁ hd₂ hap ↦ by_contra fun hdne ↦ ?_⟩)
  have hp1 : d₁ ≠ graphPoint hV z := fun hp ↦ hns
    ((isStarGraph_iff_hasParentlessPoint_exists_approxRel hV).mpr ⟨hpp, d₂, hd₂,
      fun h ↦ hdne (hp.trans h.symm), by rwa [hp, descSubgraph_point hV hz] at hap⟩)
  have hp2 : d₂ ≠ graphPoint hV z := fun hp ↦ hns
    ((isStarGraph_iff_hasParentlessPoint_exists_approxRel hV).mpr ⟨hpp, d₁, hd₁, hp1,
      by rw [hp, descSubgraph_point hV hz] at hap; exact approxRel_symm hV hap⟩)
  exact hno d₁ d₂ hd₁ hp1 hd₂ hp2 hdne hap

/-- **Theorem 11**: $\sim_{\mathrm{M}}'$ has the set property (`main.tex:588,592–597`). -/
theorem hasSetProperty_simMaxPrimeRel : HasSetProperty hV (simMaxPrimeRel hV) := by
  have hreg := isRegularGraphRel_simMaxPrimeRel hV
  refine (hasSetProperty_iff_condIII hV hreg).mpr ⟨?_, ?_⟩
  · rw [setPropCond1_iff_nonStar hV hreg]
    intro g g' hns hns' hniso hsim; by_contra hno; push Not at hno
    obtain ⟨he, hq⟩ := isGraphExt_and_isQuasiWFGraph_of_isGraphSimExt_simMaxPrimeRel hV hno.1
    obtain ⟨he', hq'⟩ := isGraphExt_and_isQuasiWFGraph_of_isGraphSimExt_simMaxPrimeRel hV hno.2
    rcases hsim.2.2 with hs | ⟨c1, c1'⟩ | ⟨c2, c2'⟩ | ⟨c3, _⟩
    · exact (not_isGraphExt_of_starIso_nonStar hV hns hns' hniso hs).1 he
    · exact hniso (isGraphIso_trans hV (c1.2.resolve_left fun h ↦ h.1 ⟨he, hq⟩)
        (isGraphIso_symm hV (c1'.2.resolve_left fun h ↦ h.1 ⟨he', hq'⟩)))
    · have ext_not_qs : ∀ {x : V},
          IsGraphExt hV x → ¬ IsGraphIso hV x (rootExt hV (qNat hV 1)) :=
        fun hx hqs ↦ not_isGraphExt_rootExt_of_hasParent hV (isAPG_qNat hV (le_refl 1))
          (hasParent_qNat_point hV (le_refl 1))
          (isGraphExt_of_isGraphIso hV (isGraphIso_symm hV hqs) hx)
      exact hniso (isGraphIso_trans hV
        ((c2.2.resolve_left fun h ↦ h.1 ⟨he, hq⟩).resolve_right (ext_not_qs he))
        (isGraphIso_symm hV
          ((c2'.2.resolve_left fun h ↦ h.1 ⟨he', hq'⟩).resolve_right (ext_not_qs he'))))
    · exact c3.2.1 ⟨he, hq⟩
  · rw [setPropCond2_iff_exists_nonroot_sim hV hreg.isGraphRel]
    intro g a hpp ha hane hnap hsim
    refine condII_nonStar_step hV (R := simMaxPrimeRel hV) hsim.1 hreg.symm hreg.trans
      (fun _ _ ↦ hreg.of_approxRel) (fun _ _ ↦ hreg.of_isGraphIso) hpp ha hane hnap hsim
      fun hns hnsa hniso ↦ ?_
    have hnot : ¬ (IsGraphExt hV g ∧ IsQuasiWFGraph hV g) := fun ⟨he, hq⟩ ↦ by
      rcases hsim.2.2 with hs | ⟨⟨_, hc1⟩, _⟩ | ⟨⟨_, hc2⟩, _⟩ | ⟨⟨_, hn, _⟩, _⟩
      · exact (not_isGraphExt_of_starIso_nonStar hV hns hnsa hniso hs).1 he
      · exact hc1.elim (·.1 ⟨he, hq⟩) fun hge ↦ hane ((setMem_singletonSet_iff hV).mp
          ((vert_singleton_of_isGraphIso_singleton hV hge
            (by rw [graphVert_gEmpty, graphPoint_gEmpty])) ▸ ha))
      · rcases hc2 with ⟨hn, _⟩ | hq1 | hqs
        · exact hn ⟨he, hq⟩
        · exact not_hasParentlessPoint_qNat hV (le_refl 1)
            ((hasParentlessPoint_iff_of_isGraphIso hV hq1).mp hpp)
        · exact hns (isStarGraph_of_isGraphIso hV hqs (isStarGraph_rootExt_of_hasParent hV
            (isAPG_qNat hV (le_refl 1)) (hasParent_qNat_point hV (le_refl 1))))
      · exact hn ⟨he, hq⟩
    by_cases hext : IsGraphExt hV g
    · exact exists_nonroot_simMaxPrimeRel_of_hasParentlessPoint_of_not_isQuasiWFGraph hV
        hsim.1 hpp fun hq ↦ hnot ⟨hext, hq⟩
    · obtain ⟨b₁, c₁, hb₁, hb₁ne, hc₁, hc₁ne, hbc, hap⟩ :=
        nonroot_approx_pair_of_not_isGraphExt hV hpp hns hext hsim.1
      exact ⟨b₁, c₁, hb₁, hb₁ne, hc₁, hc₁ne, hbc, hreg.of_approxRel hap⟩

/-- Every definable regular graph relation having the set property is contained in `simMaxRel`. -/
theorem le_simMaxRel_of_hasSetProperty {sim : V → V → Prop}
    (hdef : FODefOn V (fun xs : Fin 2 → V ↦ sim (xs 0) (xs 1)))
    (hreg : IsRegularGraphRel hV sim) (hsp : HasSetProperty hV sim)
    {g g' : V} (hgg' : sim g g') : simMaxRel hV g g' := by
  have hg := hreg.isGraphRel.isAPG_left hgg'; have hg' := hreg.isGraphRel.isAPG_right hgg'
  let s := unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')
  have hs := (isDescClosedAPGSet_iff hV).mp (isDescClosedAPGSet_union_descSubgraphSet hV hg hg')
  let b := relSepSet hV sim hdef s
  have hrb := isRegularRelOn_of_mem hV (isRelOn_relSepSet hV hdef s)
    (fun _ _ ↦ kuratowskiPair_mem_relSepSet_iff hV) (fun x hx ↦ (hs x hx).1)
    (fun x hx ↦ hreg.refl (hs x hx).1) (fun _ _ _ _ h ↦ hreg.symm h)
    (fun _ _ _ _ _ _ h₁ h₂ ↦ hreg.trans h₁ h₂) (fun _ _ _ _ h ↦ hreg.of_approxRel h)
    (fun _ _ _ _ h ↦ hreg.of_isGraphIso h)
  have hns : ∀ {x : V}, x ∈ₛ s → ¬ IsGraphSimExt hV sim x → ¬ IsRelSimExtOn hV b x :=
    fun {x} hx hne hext ↦ hne ⟨(hs x hx).1, fun a₁ a₂ h₁ h₂ hsim ↦ hext.2 a₁ a₂ h₁ h₂
      ((kuratowskiPair_mem_relSepSet_iff hV).mpr ⟨(hs x hx).2 _ h₁, (hs x hx).2 _ h₂, hsim⟩)⟩
  obtain ⟨h1, h2⟩ := (hasSetProperty_iff_condIII hV hreg).mp hsp
  refine (simMaxRel_iff hV).mpr ⟨hg, hg', b, hrb,
    (relSetPropCond1On_iff hV).mpr fun x y hx hy hni hm ↦
      ((setPropCond1_iff_not_ext hV).mp h1 x y hni
        ((kuratowskiPair_mem_relSepSet_iff hV).mp hm).2.2).imp (hns hx) (hns hy),
    (relSetPropCond2On_iff hV).mpr fun x a hx hpp ha hne hnap hm ↦ by
      obtain ⟨b₁, c₁, hb₁, hb₁ne, hc₁, hc₁ne, hbc, hsim⟩ :=
        (setPropCond2_iff_exists_nonroot_sim hV hreg.isGraphRel).mp h2 x a hpp ha hne hnap
          ((kuratowskiPair_mem_relSepSet_iff hV).mp hm).2.2
      exact ⟨b₁, c₁, hb₁, hb₁ne, hc₁, hc₁ne, hbc, (kuratowskiPair_mem_relSepSet_iff hV).mpr
        ⟨(hs x hx).2 b₁ hb₁, (hs x hx).2 c₁ hc₁, hsim⟩⟩,
    (kuratowskiPair_mem_relSepSet_iff hV).mpr
      ⟨(setMem_unionSet_iff hV).mpr (Or.inl (mem_descSubgraphSet_self hV hg)),
       (setMem_unionSet_iff hV).mpr (Or.inr (mem_descSubgraphSet_self hV hg')), hgg'⟩⟩

theorem simMaxPrimeRel_le_simMaxRel {g g' : V} (h : simMaxPrimeRel hV g g') :
    simMaxRel hV g g' :=
  le_simMaxRel_of_hasSetProperty hV ((UniformFODef.simMaxPrimeRel 0 1).foDefOn V hV)
    (isRegularGraphRel_simMaxPrimeRel hV) (hasSetProperty_simMaxPrimeRel hV) h

/-- **Theorem 11 `(I) → (III)`**: every $\sim_{\mathrm{M}}$-extensional APG is
$\sim_{\mathrm{M}}'$-extensional. -/
theorem isGraphSimExt_simMaxPrimeRel_of_simMaxRel {g : V}
    (hext : IsGraphSimExt hV (simMaxRel hV) g) :
    IsGraphSimExt hV (simMaxPrimeRel hV) g :=
  ⟨hext.1, fun a₁ a₂ h₁ h₂ hsim ↦ hext.2 a₁ a₂ h₁ h₂ (simMaxPrimeRel_le_simMaxRel hV hsim)⟩

end Theorem11Section

end Papers.arxiv_2608_21682
