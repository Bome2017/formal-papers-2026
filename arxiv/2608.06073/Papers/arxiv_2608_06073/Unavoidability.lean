module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yongxin Lan, "Improved Bounds
   for Unavoidable Claws in Tournaments", arXiv:2608.06073, https://arxiv.org/abs/2608.06073.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06073.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Unavoidability, Claw Threshold `u(n)`, and Asymptotic Claw Constant (`arXiv:2608.06073`)

Definitions and basic boundedness properties of tournament unavoidability (`IsUnavoidable`),
the finite claw threshold function $u(n)$ (`clawThreshold`), and the asymptotic claw constant
$c_{\mathrm{claw}} = \limsup_{n \to \infty} u(n)/n$ (`clawConstant`), formalized from Jiangdong Ai
and Yongxin Lan, *Improved Bounds for Unavoidable Claws in Tournaments*
(`final3__2_.tex`, `arXiv:2608.06073`).

## Main declarations

- `Papers.arxiv_2608_06073.IsUnavoidable`, `Papers.arxiv_2608_06073.isUnavoidable_iff_fin`,
  `Papers.arxiv_2608_06073.IsUnavoidable.containsCopy`,
  `Papers.arxiv_2608_06073.isUnavoidable_iff_of_iso`.
- `Papers.arxiv_2608_06073.clawThresholdSet`, `Papers.arxiv_2608_06073.clawThreshold`,
  `Papers.arxiv_2608_06073.one_mem_clawThresholdSet`,
  `Papers.arxiv_2608_06073.bddAbove_clawThresholdSet`,
  `Papers.arxiv_2608_06073.clawThreshold_le_sub_two`,
  `Papers.arxiv_2608_06073.le_clawThreshold_iff`,
  `Papers.arxiv_2608_06073.clawThreshold_le_card`.
- `Papers.arxiv_2608_06073.clawConstant`,
  `Papers.arxiv_2608_06073.clawThreshold_div_nonneg`,
  `Papers.arxiv_2608_06073.clawThreshold_div_le_one`,
  `Papers.arxiv_2608_06073.clawConstant_nonneg`,
  `Papers.arxiv_2608_06073.clawConstant_le_one`.

## Source correspondence

- `final3__2_.tex` (, lines 46–53):
  unavoidability, threshold $u(n)$, and asymptotic claw constant $c_{\mathrm{claw}}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_06073

open Function

/-- A finite digraph `H` on `U` is unavoidable (`|U|`-unavoidable) if every tournament on a
finite vertex type `V` of cardinality `Fintype.card U` contains a copy of `H`. -/
def IsUnavoidable {U : Type*} [Fintype U] (H : Digraph U) : Prop :=
  ∀ (V : Type) [Fintype V] (T : Digraph V),
    Fintype.card V = Fintype.card U → T.IsTournament → H.ContainsCopy T

/-- Definitional unfolding of `IsUnavoidable`. -/
lemma isUnavoidable_def {U : Type*} [Fintype U] (H : Digraph U) :
    IsUnavoidable H =
      (∀ (V : Type) [Fintype V] (T : Digraph V),
        Fintype.card V = Fintype.card U → T.IsTournament → H.ContainsCopy T) :=
  rfl

/-- Unavoidability of `H` reduces to tournaments on the canonical vertex type
`Fin (Fintype.card U)`. -/
theorem isUnavoidable_iff_fin {U : Type*} [Fintype U] (H : Digraph U) :
    IsUnavoidable H ↔
      ∀ T : Digraph (Fin (Fintype.card U)), T.IsTournament → H.ContainsCopy T := by
  refine ⟨fun h T hT ↦ h (Fin (Fintype.card U)) T (Fintype.card_fin _) hT,
    fun h V _ T hcard hT ↦ ?_⟩
  let e : V ≃ Fin (Fintype.card U) := Fintype.equivFinOfCardEq hcard
  let T' : Digraph (Fin (Fintype.card U)) := ⟨fun i j ↦ T.Adj (e.symm i) (e.symm j)⟩
  let φ : T.Iso T' :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp [T'] }
  exact φ.containsCopy_iff_right.mpr (h T' (φ.isTournament_iff.mp hT))

/-- Universe-polymorphic containment extraction from `IsUnavoidable H`. -/
theorem IsUnavoidable.containsCopy {U V : Type*} [Fintype U] [Fintype V] {H : Digraph U}
    (hH : IsUnavoidable H) {T : Digraph V} (hcard : Fintype.card V = Fintype.card U)
    (hT : T.IsTournament) : H.ContainsCopy T := by
  let e : V ≃ Fin (Fintype.card U) := Fintype.equivFinOfCardEq hcard
  let T' : Digraph (Fin (Fintype.card U)) := ⟨fun i j ↦ T.Adj (e.symm i) (e.symm j)⟩
  let φ : T.Iso T' :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp [T'] }
  exact φ.containsCopy_iff_right.mpr
    ((isUnavoidable_iff_fin H).mp hH T' (φ.isTournament_iff.mp hT))

/-- Digraph isomorphisms preserve and reflect unavoidability. -/
theorem isUnavoidable_iff_of_iso {U W : Type*} [Fintype U] [Fintype W] {H₁ : Digraph U}
    {H₂ : Digraph W} (φ : H₁.Iso H₂) : IsUnavoidable H₁ ↔ IsUnavoidable H₂ := by
  have hcard : Fintype.card U = Fintype.card W := Fintype.card_congr φ.toEquiv
  refine ⟨fun h V _ T hV hT ↦ φ.containsCopy_iff_left.mp (h V T (hV.trans hcard.symm) hT),
    fun h V _ T hV hT ↦ φ.containsCopy_iff_left.mpr (h V T (hV.trans hcard) hT)⟩

/-- The set of branch bounds `d : ℕ` such that every `(n - 1)`-partition claw with at most `d`
branches is unavoidable. -/
def clawThresholdSet (n : ℕ) : Set ℕ :=
  {d : ℕ | ∀ μ : Nat.Partition (n - 1), μ.parts.card ≤ d → IsUnavoidable (clawDigraph μ)}

/-- Definitional unfolding of `clawThresholdSet`. -/
lemma clawThresholdSet_def (n : ℕ) :
    clawThresholdSet n =
      {d : ℕ | ∀ μ : Nat.Partition (n - 1), μ.parts.card ≤ d → IsUnavoidable (clawDigraph μ)} :=
  rfl

/-- Membership characterization for `clawThresholdSet`. -/
@[simp, grind =]
theorem mem_clawThresholdSet_iff {n d : ℕ} :
    d ∈ clawThresholdSet n ↔
      ∀ μ : Nat.Partition (n - 1), μ.parts.card ≤ d → IsUnavoidable (clawDigraph μ) :=
  .rfl

/-- The claw threshold `u(n)`: the supremum of all `d : ℕ` for which every claw on `n` vertices
(for `n ≥ 1`) with at most `d` branches is unavoidable. -/
noncomputable def clawThreshold (n : ℕ) : ℕ :=
  sSup (clawThresholdSet n)

/-- Definitional unfolding of `clawThreshold`. -/
lemma clawThreshold_def (n : ℕ) :
    clawThreshold n =
      sSup {d : ℕ | ∀ μ : Nat.Partition (n - 1),
        μ.parts.card ≤ d → IsUnavoidable (clawDigraph μ)} :=
  rfl

private lemma clawThreshold_eq_sSup (n : ℕ) :
    clawThreshold n = sSup (clawThresholdSet n) :=
  rfl

/-- For `1 ≤ n`, every `1`-branch claw on `n` vertices is unavoidable (by Rédei's theorem), so
`1 ∈ clawThresholdSet n`. -/
theorem one_mem_clawThresholdSet {n : ℕ} (hn : 1 ≤ n) : 1 ∈ clawThresholdSet n := by
  intro μ hcard
  rw [isUnavoidable_iff_fin]
  intro T hT
  have hcard_eq : Fintype.card (ClawVertex (μ.parts.sort (· ≥ ·))) = n := by
    rw [card_clawVertex_partition]; omega
  have hneV : Nonempty (Fin (Fintype.card (ClawVertex (μ.parts.sort (· ≥ ·))))) :=
    Fintype.card_pos_iff.mp (by rw [Fintype.card_fin, hcard_eq]; omega)
  rcases Nat.eq_zero_or_pos μ.parts.card with hc0 | hc1
  · have hparts0 : μ.parts = 0 := Multiset.card_eq_zero.mp hc0
    obtain ⟨v₀⟩ := hneV
    exact ⟨clawDigraphCopyOfPerm (L := []) (by simpa using hparts0)
      (clawOfListCopyOfBranches v₀ (fun i _ ↦ Fin.elim0 i) (fun i _ ↦ Fin.elim0 i)
        (fun p _ _ ↦ Fin.elim0 p.1) (fun i _ ↦ Fin.elim0 i) (fun i _ _ ↦ Fin.elim0 i))⟩
  · have hc_eq : μ.parts.card = 1 := by omega
    obtain ⟨m, hm⟩ := Multiset.card_eq_one.mp hc_eq
    have hm_val : m = n - 1 := by
      have hs := μ.parts_sum
      rw [hm, Multiset.sum_singleton] at hs
      exact hs
    obtain ⟨s, t, p, hp_path, -, hp_len⟩ := hT.exists_hamiltonian_path
    let L := p.vertices
    have hL_nodup : L.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp hp_path
    have hL_chain : L.IsChain T.Adj := Digraph.isChain_vertices p
    have hL_len : L.length = m + 1 := by
      have hvlen : p.vertices.length = p.length + 1 :=
        @Quiver.Path.vertices_length _ ⟨T.AdjHom⟩ s t p
      have hcardV : Fintype.card (Fin (Fintype.card (ClawVertex (μ.parts.sort (· ≥ ·))))) =
          m + 1 := by
        rw [Fintype.card_fin, hcard_eq, hm_val]
        omega
      change L.length = p.length + 1 at hvlen
      omega
    have hL0 : 0 < L.length := by omega
    let r := L[0]
    have fin_eq_zero : ∀ i : Fin ([m] : List ℕ).length, i = 0 := fun i ↦ by fin_cases i; rfl
    let branch : (i : Fin ([m] : List ℕ).length) → Fin ([m] : List ℕ)[i] →
        Fin (Fintype.card (ClawVertex (μ.parts.sort (· ≥ ·)))) :=
      fun i j ↦ L[j.1 + 1]'(by
        have hi0 := fin_eq_zero i
        have hj : j.1 < m := by simpa [hi0] using j.isLt
        omega)
    have hcopy : (clawOfList [m]).Copy T := by
      refine clawOfListCopyOfBranches r branch ?_ ?_ ?_ ?_
      · intro i j heq
        have hi0 := fin_eq_zero i
        have hj : j.1 < m := by simpa [hi0] using j.isLt
        have hidx : (⟨j.1 + 1, by omega⟩ : Fin L.length) = ⟨0, hL0⟩ :=
          (List.nodup_iff_injective_getElem.mp hL_nodup) heq
        have hval : j.1 + 1 = 0 := congrArg Fin.val hidx
        omega
      · intro p q hpq
        rcases p with ⟨i₁, j₁⟩
        rcases q with ⟨i₂, j₂⟩
        have hi : i₁ = i₂ := (fin_eq_zero i₁).trans (fin_eq_zero i₂).symm
        subst hi
        have hi0 := fin_eq_zero i₁
        have hj₁ : j₁.1 < m := by simpa [hi0] using j₁.isLt
        have hj₂ : j₂.1 < m := by simpa [hi0] using j₂.isLt
        have hidx : (⟨j₁.1 + 1, by omega⟩ : Fin L.length) = ⟨j₂.1 + 1, by omega⟩ :=
          (List.nodup_iff_injective_getElem.mp hL_nodup) hpq
        have hval : j₁.1 = j₂.1 := by
          have h : j₁.1 + 1 = j₂.1 + 1 := congrArg Fin.val hidx
          omega
        exact Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr hval)
      · intro i h0
        have hi0 := fin_eq_zero i
        have hm0 : 0 < m := by simpa [hi0] using h0
        exact List.isChain_iff_getElem.mp hL_chain 0 (by omega)
      · intro i j hj1
        have hi0 := fin_eq_zero i
        have hj1' : j + 1 < m := by simpa [hi0] using hj1
        exact List.isChain_iff_getElem.mp hL_chain (j + 1) (by omega)
    exact ⟨clawDigraphCopyOfPerm (by rw [hm]; rfl) hcopy⟩

private def noSourceFinTournament (n : ℕ) : Digraph (Fin n) where
  Adj u v :=
    if u.1 = 0 ∧ v.1 = n - 1 then False
    else if u.1 = n - 1 ∧ v.1 = 0 then True
    else u < v

private theorem isTournament_noSourceFinTournament {n : ℕ} (hn : 3 ≤ n) :
    (noSourceFinTournament n).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun u hu ↦ ?_, fun u v hne ↦ ?_⟩
  · dsimp only [noSourceFinTournament] at hu
    split_ifs at hu
    · omega
    · exact lt_irrefl u hu
  · dsimp only [noSourceFinTournament]
    by_cases h0n : u.1 = 0 ∧ v.1 = n - 1
    · rw [ite_eq_left h0n, ite_eq_right (by omega), ite_eq_left ⟨h0n.2, h0n.1⟩]
      decide
    · by_cases hn0 : u.1 = n - 1 ∧ v.1 = 0
      · rw [ite_eq_right (by omega), ite_eq_left hn0, ite_eq_left ⟨hn0.2, hn0.1⟩]
        decide
      · rw [ite_eq_right h0n, ite_eq_right hn0, ite_eq_right (fun h ↦ hn0 ⟨h.2, h.1⟩),
          ite_eq_right (fun h ↦ h0n ⟨h.2, h.1⟩)]
        exact ⟨lt_asymm, fun hvu ↦ (lt_or_gt_of_ne hne).resolve_right hvu⟩

private theorem exists_adj_noSourceFinTournament {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    ∃ u : Fin n, (noSourceFinTournament n).Adj u v := by
  by_cases hv0 : v.1 = 0
  · refine ⟨⟨n - 1, by omega⟩, ?_⟩
    dsimp only [noSourceFinTournament]
    rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, hv0⟩]
    trivial
  · by_cases hvn : v.1 = n - 1
    · refine ⟨⟨1, by omega⟩, ?_⟩
      dsimp only [noSourceFinTournament]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact Fin.lt_def.mpr (by dsimp only; omega)
    · refine ⟨⟨0, by omega⟩, ?_⟩
      dsimp only [noSourceFinTournament]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact Fin.lt_def.mpr (by dsimp only; omega)

private theorem le_sub_two_of_mem_clawThresholdSet {n d : ℕ} (hn : 3 ≤ n)
    (hd : d ∈ clawThresholdSet n) : d ≤ n - 2 := by
  by_contra hlt
  have hle : n - 1 ≤ d := by omega
  let μ := TauCeti.Nat.Partition.ones (n - 1)
  have hcard_parts : μ.parts.card ≤ d := by
    simpa [μ, TauCeti.Nat.Partition.ones_parts] using hle
  have hunav : IsUnavoidable (clawDigraph μ) := hd μ hcard_parts
  have hcard_eq : Fintype.card (Fin n) =
      Fintype.card (ClawVertex (μ.parts.sort (· ≥ ·))) := by
    rw [Fintype.card_fin, card_clawVertex_partition]; omega
  have hT := isTournament_noSourceFinTournament hn
  obtain ⟨f⟩ := hunav.containsCopy hcard_eq hT
  have hsurj : Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard_eq.symm⟩ |>.2
  obtain ⟨u, hu⟩ := exists_adj_noSourceFinTournament hn (f none)
  obtain ⟨x, rfl⟩ := hsurj u
  cases x with
  | none => exact hT.isLoopless.not_adj_self _ hu
  | some p =>
    rcases p with ⟨i, j⟩
    have hmem : (μ.parts.sort (· ≥ ·))[i] ∈ μ.parts :=
      (Multiset.mem_sort _).mp (List.getElem_mem i.isLt)
    have hmem1 : (μ.parts.sort (· ≥ ·))[i] ∈ Multiset.replicate (n - 1) 1 :=
      Eq.mp (congrArg ((μ.parts.sort (· ≥ ·))[i] ∈ ·)
        (TauCeti.Nat.Partition.ones_parts (n - 1))) hmem
    have hlen_eq : (μ.parts.sort (· ≥ ·))[i] = 1 := (Multiset.mem_replicate.mp hmem1).2
    have hj0 : j.1 = 0 := by have := j.isLt; omega
    have hadj : (clawDigraph μ).Adj none (some ⟨i, j⟩) := hj0
    exact hT.isOriented.not_adj_symm (f.map_adj hadj) hu

/-- For `3 ≤ n`, `clawThresholdSet n` is bounded above (by `n - 2`). -/
theorem bddAbove_clawThresholdSet {n : ℕ} (hn : 3 ≤ n) : BddAbove (clawThresholdSet n) :=
  ⟨n - 2, fun _ hd ↦ le_sub_two_of_mem_clawThresholdSet hn hd⟩

/-- For `3 ≤ n`, `clawThreshold n ≤ n - 2`. -/
theorem clawThreshold_le_sub_two {n : ℕ} (hn : 3 ≤ n) : clawThreshold n ≤ n - 2 :=
  csSup_le ⟨1, one_mem_clawThresholdSet (by omega)⟩
    fun _ hd ↦ le_sub_two_of_mem_clawThresholdSet hn hd

/-- For `3 ≤ n`, `d ≤ clawThreshold n` holds if and only if every `(n - 1)`-partition claw with
at most `d` branches is unavoidable. -/
theorem le_clawThreshold_iff {n d : ℕ} (hn : 3 ≤ n) :
    d ≤ clawThreshold n ↔
      ∀ μ : Nat.Partition (n - 1), μ.parts.card ≤ d → IsUnavoidable (clawDigraph μ) := by
  constructor
  · intro hd μ hcard
    have hmem : clawThreshold n ∈ clawThresholdSet n :=
      Nat.sSup_mem ⟨1, one_mem_clawThresholdSet (by omega)⟩ (bddAbove_clawThresholdSet hn)
    exact hmem μ (hcard.trans hd)
  · intro hd
    exact le_csSup (bddAbove_clawThresholdSet hn) hd

private theorem not_bddAbove_clawThresholdSet_of_le_two {n : ℕ} (hn : n ≤ 2) :
    ¬ BddAbove (clawThresholdSet n) := by
  rintro ⟨b, hb⟩
  have hmem : b + 1 ∈ clawThresholdSet n := by
    intro μ _
    rw [isUnavoidable_iff_fin]
    intro T hT
    rcases Nat.le_or_eq_of_le_succ hn with hn1 | rfl
    · have hn0 : n - 1 = 0 := by omega
      have hparts0 : μ.parts = 0 := Multiset.eq_zero_of_forall_notMem fun a ha ↦ by
        have hpos := μ.parts_pos ha
        have hle := μ.le_of_mem_parts ha
        omega
      have hcard_eq : Fintype.card (ClawVertex (μ.parts.sort (· ≥ ·))) = 1 := by
        rw [card_clawVertex_partition, hn0]
      have hne : Nonempty (Fin (Fintype.card (ClawVertex (μ.parts.sort (· ≥ ·))))) :=
        Fintype.card_pos_iff.mp (by rw [Fintype.card_fin, hcard_eq]; decide)
      obtain ⟨v₀⟩ := hne
      exact ⟨clawDigraphCopyOfPerm (L := []) (by simpa using hparts0)
        (clawOfListCopyOfBranches v₀ (fun i _ ↦ Fin.elim0 i) (fun i _ ↦ Fin.elim0 i)
          (fun p _ _ ↦ Fin.elim0 p.1) (fun i _ ↦ Fin.elim0 i) (fun i _ _ ↦ Fin.elim0 i))⟩
    · have hparts1 : μ.parts = {1} := Nat.Partition.partition_one_parts μ
      have hcard_eq : Fintype.card (Fin (Fintype.card (ClawVertex (μ.parts.sort (· ≥ ·))))) =
          2 := by
        rw [Fintype.card_fin, card_clawVertex_partition]
      let e : Fin 2 ≃ Fin (Fintype.card (ClawVertex (μ.parts.sort (· ≥ ·)))) :=
        (Fintype.equivFinOfCardEq hcard_eq).symm
      have hne : e 0 ≠ e 1 := e.injective.ne Fin.zero_ne_one
      obtain ⟨r, b', hrb⟩ : ∃ r b', T.Adj r b' := by
        rcases hT.adj_or_adj hne with h | h
        · exact ⟨e 0, e 1, h⟩
        · exact ⟨e 1, e 0, h⟩
      let branch : (i : Fin ([1] : List ℕ).length) → Fin ([1] : List ℕ)[i] →
          Fin (Fintype.card (ClawVertex (μ.parts.sort (· ≥ ·)))) :=
        fun _ _ ↦ b'
      have fin_i0 : ∀ i : Fin ([1] : List ℕ).length, i = 0 := fun i ↦ by fin_cases i; rfl
      have hcopy : (clawOfList [1]).Copy T := by
        refine clawOfListCopyOfBranches r branch ?_ ?_ ?_ ?_
        · intro _ _ heq
          exact hT.isLoopless.not_adj_self r (heq ▸ hrb)
        · intro p q _
          rcases p with ⟨i₁, j₁⟩
          rcases q with ⟨i₂, j₂⟩
          have hi : i₁ = i₂ := (fin_i0 i₁).trans (fin_i0 i₂).symm
          subst hi
          have hi0 := fin_i0 i₁
          subst hi0
          have hj : j₁ = j₂ := by fin_cases j₁; fin_cases j₂; rfl
          subst hj
          rfl
        · intro _ _; exact hrb
        · intro i j hj1
          have hi0 := fin_i0 i
          subst hi0
          simp at hj1
      exact ⟨clawDigraphCopyOfPerm hparts1 hcopy⟩
  have hle := hb hmem
  omega

/-- For every `n : ℕ`, `clawThreshold n ≤ n`. -/
theorem clawThreshold_le_card (n : ℕ) : clawThreshold n ≤ n := by
  rcases le_or_gt n 2 with hn | hn
  · rw [clawThreshold_eq_sSup,
      Nat.sSup_of_not_bddAbove (not_bddAbove_clawThresholdSet_of_le_two hn)]
    exact Nat.zero_le n
  · exact (clawThreshold_le_sub_two hn).trans (Nat.sub_le n 2)

/-- The asymptotic claw constant `c_claw = limsup_{n → ∞} u(n) / n`. -/
noncomputable def clawConstant : ℝ :=
  Filter.limsup (fun n : ℕ ↦ (clawThreshold n : ℝ) / (n : ℝ)) Filter.atTop

/-- Definitional unfolding of `clawConstant`. -/
lemma clawConstant_def :
    clawConstant =
      Filter.limsup (fun n : ℕ ↦ (clawThreshold n : ℝ) / (n : ℝ)) Filter.atTop :=
  rfl

/-- Every normalized claw threshold `u(n) / n` is nonnegative. -/
theorem clawThreshold_div_nonneg (n : ℕ) : 0 ≤ (clawThreshold n : ℝ) / (n : ℝ) := by
  positivity

/-- Every normalized claw threshold `u(n) / n` is at most `1`. -/
theorem clawThreshold_div_le_one (n : ℕ) : (clawThreshold n : ℝ) / (n : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hn)]
    exact_mod_cast clawThreshold_le_card n

/-- The asymptotic claw constant satisfies `0 ≤ c_claw`. -/
theorem clawConstant_nonneg : 0 ≤ clawConstant := by
  rw [clawConstant_def]
  exact Filter.le_limsup_of_frequently_le
    (Filter.Eventually.of_forall clawThreshold_div_nonneg).frequently
    (Filter.isBoundedUnder_of ⟨1, clawThreshold_div_le_one⟩)

/-- The asymptotic claw constant satisfies `c_claw ≤ 1`. -/
theorem clawConstant_le_one : clawConstant ≤ 1 := by
  rw [clawConstant_def]
  exact Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le Filter.atTop clawThreshold_div_nonneg)
    (Filter.Eventually.of_forall clawThreshold_div_le_one)

end Papers.arxiv_2608_06073
