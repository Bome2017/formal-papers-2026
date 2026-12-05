module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Claramunt, "Combinatorial
   approximations of dynamical systems: a separated graph approach", arXiv:2603.14540v1,
   https://arxiv.org/abs/2603.14540v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14540.HDiagramPaths

/-!
# Global Periodicity of Homeomorphisms and `h`-Diagrams

This module formalizes the characterization of globally periodic homeomorphisms (`h ^ m = 1`) in
terms of global periodicity of the associated two-colored separated Bratteli $h$-diagram under
standard Lean axioms, following Joan Claramunt, *Combinatorial approximations of dynamical
systems: a separated graph approach* (`arXiv:2603.14540v1`), Section 4.1 (lines 1655–1735).

## Main declarations

* `Papers.arxiv_2603_14540.HasGlobalPeriodicity`: combinatorial global periodicity of period `m`
  for an $h$-diagram, requiring every alternating finite path with `m` red edges to share source
  and range with a purely blue finite path.
* `Papers.arxiv_2603_14540.length_mem_of_isAlternatingPath_redEdgeCount`: length bounds
  $2m - 1$, $2m$, or $2m + 1$ for alternating paths containing $m \ge 1$ red edges.
* `Papers.arxiv_2603_14540.hasGlobalPeriodicity_iff_length_two_mul_sub_one`: reduction of global
  periodicity for $m \ge 1$ to alternating paths of length $2m - 1$.
* `Papers.arxiv_2603_14540.hasGlobalPeriodicity_iff_pow_eq_one`,
  `Papers.arxiv_2603_14540.pow_eq_one_iff_hasGlobalPeriodicity`: equivalence
  `HasGlobalPeriodicity h P m ↔ h ^ m = 1` for every `m : ℕ` and every $h$-refined partition
  sequence `P`.
* `Papers.arxiv_2603_14540.hasGlobalPeriodicity_boolNot_two`,
  `Papers.arxiv_2603_14540.not_hasGlobalPeriodicity_boolNot_one`,
  `Papers.arxiv_2603_14540.exists_boolNot_globalPeriodicity_witness`: positive (`m = 2`) and
  negative (`m = 1`) non-vacuous benchmark witnesses on `Bool` with `boolNotHomeomorph`.

## Source correspondence

* `sep_graphs_dynam_syst.tex`, Section 4.1 (lines 1655–1735):
  - `\label{definition:global_periodicity}`: `HasGlobalPeriodicity`.
  - Remark (line 1666): `length_mem_of_isAlternatingPath_redEdgeCount`,
    `hasGlobalPeriodicity_iff_length_two_mul_sub_one`.
  - `\label{theorem:global_periodicity}`: `pow_eq_one_iff_hasGlobalPeriodicity`,
    `hasGlobalPeriodicity_iff_pow_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_14540

open Function Set TopologicalSpace
open TauCeti.Quiver (TotalPath)

universe u

/-! ### 1. Global periodicity of `h`-diagrams -/

section Definition
variable {X : Type u} [TopologicalSpace X]

/-- An $h$-diagram associated with `h : X ≃ₜ X` and `P` has *global periodicity `m`* if every
finite alternating path `μ` containing exactly `m` red edges shares its source and range with a
purely blue finite path `μ'`. -/
def HasGlobalPeriodicity (h : X ≃ₜ X)
    (P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)) (m : ℕ) : Prop :=
  ∀ μ : TotalPath (HDiagramVertex h P), IsAlternatingPath μ → redEdgeCount μ = m →
    ∃ μ' : TotalPath (HDiagramVertex h P), IsBluePath μ' ∧ μ'.1 = μ.1 ∧ μ'.2.1 = μ.2.1

theorem hasGlobalPeriodicity_def (h : X ≃ₜ X)
    (P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)) (m : ℕ) :
    HasGlobalPeriodicity h P m =
      (∀ μ : TotalPath (HDiagramVertex h P), IsAlternatingPath μ → redEdgeCount μ = m →
        ∃ μ' : TotalPath (HDiagramVertex h P),
          IsBluePath μ' ∧ μ'.1 = μ.1 ∧ μ'.2.1 = μ.2.1) := by rfl

@[simp, grind =] theorem hasGlobalPeriodicity_iff {h : X ≃ₜ X}
    {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)} {m : ℕ} :
    HasGlobalPeriodicity h P m ↔
      ∀ μ : TotalPath (HDiagramVertex h P), IsAlternatingPath μ → redEdgeCount μ = m →
        ∃ μ' : TotalPath (HDiagramVertex h P),
          IsBluePath μ' ∧ μ'.1 = μ.1 ∧ μ'.2.1 = μ.2.1 := Iff.rfl

/-- Every $h$-diagram trivially has global periodicity `0`, since any path with `0` red edges is
already purely blue. -/
theorem hasGlobalPeriodicity_zero (h : X ≃ₜ X)
    (P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    HasGlobalPeriodicity h P 0 := fun μ _ hred ↦
  ⟨μ, (redEdgeCount_eq_zero_iff_isBluePath μ).mp hred, rfl, rfl⟩

end Definition

/-! ### 2. Length bounds and reduction to `(2m - 1)`-paths -/

section AlternatingLength
variable {X : Type u} [TopologicalSpace X]
variable {h : X ≃ₜ X} {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}

private def colorList (μ : TotalPath (HDiagramVertex h P)) : List EdgeColor :=
  (totalPathIncomingEdgeList μ).map (fun g ↦ g.hom.color)

private def redCount : List EdgeColor → ℕ
  | [] => 0
  | .red :: cs => redCount cs + 1
  | .blue :: cs => redCount cs

private theorem redCount_eq_length_filter (cs : List EdgeColor) :
    redCount cs = (cs.filter (· == .red)).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [redCount, ih]

private theorem redCount_colorList (μ : TotalPath (HDiagramVertex h P)) :
    redCount (colorList μ) = redEdgeCount μ := by
  rw [redCount_eq_length_filter, redEdgeCount_def, colorList]
  induction totalPathIncomingEdgeList μ with
  | nil => rfl
  | cons g gs ih => cases hg : g.hom.color <;> simp [hg, ih]

private theorem length_colorList (μ : TotalPath (HDiagramVertex h P)) :
    (colorList μ).length = μ.2.2.length := by
  rw [colorList, List.length_map, length_totalPathIncomingEdgeList]

private theorem isChain_colorList_iff {μ : TotalPath (HDiagramVertex h P)} :
    (colorList μ).IsChain (· ≠ ·) ↔ IsAlternatingPath μ := by
  rw [isAlternatingPath_iff, colorList, List.isChain_map]

private theorem red_cons_chain_length :
    ∀ n : ℕ, ∀ rest : List EdgeColor, rest.length = n →
      (EdgeColor.red :: rest).IsChain (· ≠ ·) →
      1 ≤ redCount (.red :: rest) ∧
        (((EdgeColor.red :: rest).length = 2 * redCount (.red :: rest) - 1 ∧
            (EdgeColor.red :: rest).getLast? = some .red) ∨
          ((EdgeColor.red :: rest).length = 2 * redCount (.red :: rest) ∧
            (EdgeColor.red :: rest).getLast? = some .blue)) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro rest hlen hchain
    rcases rest with _ | ⟨b, _ | ⟨c, rest'⟩⟩
    · refine ⟨by simp [redCount], Or.inl ⟨by simp [redCount], rfl⟩⟩
    · obtain ⟨hnb, _⟩ := List.isChain_cons_cons.mp hchain
      obtain rfl : b = .blue := EdgeColor.ne_red_iff.mp hnb.symm
      refine ⟨by simp [redCount], Or.inr ⟨by simp [redCount], rfl⟩⟩
    · obtain ⟨hnb, htail⟩ := List.isChain_cons_cons.mp hchain
      obtain ⟨hbc, htail'⟩ := List.isChain_cons_cons.mp htail
      obtain rfl : b = .blue := EdgeColor.ne_red_iff.mp hnb.symm
      obtain rfl : c = .red := EdgeColor.ne_blue_iff.mp hbc.symm
      obtain ⟨hk, hcases⟩ := ih rest'.length (by simp [← hlen]) rest' rfl htail'
      have hcnt : redCount (.red :: .blue :: .red :: rest') = redCount (.red :: rest') + 1 := by
        simp [redCount]
      have hlen' : (EdgeColor.red :: .blue :: .red :: rest').length =
          (EdgeColor.red :: rest').length + 2 := by simp
      have hlast : (EdgeColor.red :: .blue :: .red :: rest').getLast? =
          (EdgeColor.red :: rest').getLast? := by
        rw [List.getLast?_cons_cons, List.getLast?_cons_cons]
      refine ⟨by omega, ?_⟩
      rcases hcases with ⟨hl, hg⟩ | ⟨hl, hg⟩
      · exact Or.inl ⟨by omega, hlast.trans hg⟩
      · exact Or.inr ⟨by omega, hlast.trans hg⟩

private theorem chain_length_cases {cs : List EdgeColor} (hchain : cs.IsChain (· ≠ ·))
    (hm : 1 ≤ redCount cs) :
    cs.length = 2 * redCount cs - 1 ∨ cs.length = 2 * redCount cs ∨
      cs.length = 2 * redCount cs + 1 := by
  rcases cs with _ | ⟨a, rest⟩
  · simp [redCount] at hm
  · cases a with
    | red =>
      obtain ⟨-, (⟨h, _⟩ | ⟨h, _⟩)⟩ := red_cons_chain_length rest.length rest rfl hchain
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    | blue =>
      rcases rest with _ | ⟨b, rest'⟩
      · simp [redCount] at hm
      · obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hchain
        obtain rfl : b = .red := EdgeColor.ne_blue_iff.mp hab.symm
        obtain ⟨hk, (⟨h, _⟩ | ⟨h, _⟩)⟩ := red_cons_chain_length rest'.length rest' rfl htail
        · have hcnt : redCount (.blue :: .red :: rest') = redCount (.red :: rest') := by
            simp [redCount]
          have hlen : (EdgeColor.blue :: .red :: rest').length =
              (EdgeColor.red :: rest').length + 1 := rfl
          exact Or.inr (Or.inl (by omega))
        · have hcnt : redCount (.blue :: .red :: rest') = redCount (.red :: rest') := by
            simp [redCount]
          have hlen : (EdgeColor.blue :: .red :: rest').length =
              (EdgeColor.red :: rest').length + 1 := rfl
          exact Or.inr (Or.inr (by omega))

private theorem red_head_last_of_length_two_mul_sub_one {cs : List EdgeColor}
    (hchain : cs.IsChain (· ≠ ·)) (hm : 1 ≤ redCount cs)
    (hhead : cs.head? = some .red) (hlast : cs.getLast? = some .red) :
    cs.length = 2 * redCount cs - 1 := by
  rcases cs with _ | ⟨a, rest⟩
  · simp at hhead
  · cases a with
    | blue => simp at hhead
    | red =>
      obtain ⟨-, (⟨h, _⟩ | ⟨_, hg⟩)⟩ := red_cons_chain_length rest.length rest rfl hchain
      · exact h
      · rw [hg] at hlast; cases hlast

/-- An alternating finite path with `m ≥ 1` red edges has length `2 * m - 1`, `2 * m`, or
`2 * m + 1`. -/
theorem length_mem_of_isAlternatingPath_redEdgeCount {μ : TotalPath (HDiagramVertex h P)}
    (hμ : IsAlternatingPath μ) {m : ℕ} (hm : 1 ≤ m) (hred : redEdgeCount μ = m) :
    μ.2.2.length = 2 * m - 1 ∨ μ.2.2.length = 2 * m ∨ μ.2.2.length = 2 * m + 1 := by
  have hchain := isChain_colorList_iff.mpr hμ
  have hcnt : redCount (colorList μ) = m := (redCount_colorList μ).trans hred
  simpa only [length_colorList, hcnt] using chain_length_cases hchain (hcnt ▸ hm)

private theorem path_split_head {w v : HDiagramVertex h P} (p : Quiver.Path w v)
    (hp : 0 < p.length) :
    ∃ (c : HDiagramVertex h P) (e : w ⟶ c) (r : Quiver.Path c v),
      p = e.toPath.comp r ∧ r.length + 1 = p.length := by
  induction p with
  | nil => simp at hp
  | @cons b d q e ih =>
    by_cases hq : q.length = 0
    · obtain rfl : w = b := q.eq_of_length_zero hq
      obtain rfl : q = .nil := q.eq_nil_of_length_zero hq
      exact ⟨d, e, .nil, rfl, rfl⟩
    · obtain ⟨c, e₀, r, rfl, hr⟩ := ih (Nat.pos_of_ne_zero hq)
      exact ⟨c, e₀, r.cons e, (Quiver.Path.comp_cons e₀.toPath r e).symm,
        by simp only [Quiver.Path.length_cons] at hr ⊢; omega⟩

private theorem totalPath_mul?_of_eq {x y : TotalPath (HDiagramVertex h P)} (hyx : y.2.1 = x.1) :
    x.mul? y = some ⟨y.1, x.2.1, (hyx ▸ y.2.2).comp x.2.2⟩ :=
  TotalPath.mul?_eq_some_iff.mpr ⟨hyx, rfl⟩

private theorem trim_blue_ends {μ : TotalPath (HDiagramVertex h P)}
    (hμ : IsAlternatingPath μ) {m : ℕ} (hm : 1 ≤ m) (hred : redEdgeCount μ = m) :
    ∃ (b_r μ₂ b_s : TotalPath (HDiagramVertex h P)) (mid : TotalPath (HDiagramVertex h P)),
      IsBluePath b_r ∧ IsBluePath b_s ∧
        μ₂.mul? b_s = some mid ∧ b_r.mul? mid = some μ ∧
        IsAlternatingPath μ₂ ∧ redEdgeCount μ₂ = m ∧ μ₂.2.2.length = 2 * m - 1 := by
  obtain ⟨w, v, p⟩ := μ
  have hp_pos : 0 < p.length := by
    by_contra h0; have hnil : p.length = 0 := by omega
    obtain rfl : w = v := p.eq_of_length_zero hnil
    obtain rfl : p = .nil := p.eq_nil_of_length_zero hnil
    have hz : redEdgeCount (TotalPath.nil w) = 0 := redEdgeCount_nil w
    rw [TotalPath.nil_def] at hz
    omega
  -- Trim an optional blue edge at the range end `v`.
  obtain ⟨b_r, μ₁, hbr_blue, hmul_r, hμ₁_alt, hμ₁_red, hμ₁_head⟩ :
      ∃ b_r μ₁ : TotalPath (HDiagramVertex h P),
        IsBluePath b_r ∧ b_r.mul? μ₁ = some ⟨w, v, p⟩ ∧
        IsAlternatingPath μ₁ ∧ redEdgeCount μ₁ = m ∧
        (colorList μ₁).head? = some .red := by
    cases p with
    | nil => simp at hp_pos
    | @cons u _ q e =>
      cases he : e.color with
      | red =>
        refine ⟨TotalPath.nil v, ⟨w, v, q.cons e⟩, isBluePath_nil v,
          TotalPath.nil_mul? ⟨w, v, q.cons e⟩, hμ, hred, ?_⟩
        simp [colorList, totalPathIncomingEdgeList_mk, he]
      | blue =>
        have hmul : TotalPath.mul? (TotalPath.ofHom e) ⟨w, u, q⟩ = some ⟨w, v, q.cons e⟩ := by
          rw [TotalPath.ofHom_def]; exact TotalPath.mul?_mk e.toPath q
        have hblue_e : IsBluePath (TotalPath.ofHom e) := (isBluePath_ofHom e).mpr he
        have hq_alt : IsAlternatingPath ⟨w, u, q⟩ := ((isAlternatingPath_cons q e).mp hμ).1
        have hq_head_ne : ∀ g ∈ (totalPathIncomingEdgeList
            (⟨w, u, q⟩ : TotalPath (HDiagramVertex h P))).head?,
            e.color ≠ g.hom.color := ((isAlternatingPath_cons q e).mp hμ).2
        have hq_red : redEdgeCount ⟨w, u, q⟩ = m := by
          have hr := redEdgeCount_mul? hmul
          rw [redEdgeCount_ofHom, ite_eq_right_iff.mpr (by simp [he]), Nat.zero_add] at hr
          exact hr.symm.trans hred
        have hq_ne :
            totalPathIncomingEdgeList (⟨w, u, q⟩ : TotalPath (HDiagramVertex h P)) ≠ [] := by
          intro hempty
          have hz : redEdgeCount (⟨w, u, q⟩ : TotalPath (HDiagramVertex h P)) = 0 := by
            simp [redEdgeCount_def, hempty]
          omega
        cases hl : totalPathIncomingEdgeList (⟨w, u, q⟩ : TotalPath (HDiagramVertex h P)) with
        | nil => exact (hq_ne hl).elim
        | cons g gs =>
          have hgc : g.hom.color = .red := by
            have := hq_head_ne g (by simp [hl])
            rw [he] at this
            exact EdgeColor.ne_blue_iff.mp this.symm
          refine ⟨TotalPath.ofHom e, ⟨w, u, q⟩, hblue_e, hmul, hq_alt, hq_red, ?_⟩
          simp [colorList, hl, hgc]
  -- Trim an optional blue edge at the source end `μ₁.1`.
  have hμ₁_pos : 0 < μ₁.2.2.length := by
    by_contra h0; have hnil : μ₁.2.2.length = 0 := by omega
    have heq := TotalPath.eq_nil_of_length_eq_zero hnil
    rw [heq, redEdgeCount_nil] at hμ₁_red; omega
  obtain ⟨w₁, v₁, p₁⟩ := μ₁
  obtain ⟨c, e', r, rfl, _⟩ := path_split_head p₁ hμ₁_pos
  have hmul_split :
      TotalPath.mul? (⟨c, v₁, r⟩ : TotalPath (HDiagramVertex h P)) (TotalPath.ofHom e') =
        some ⟨w₁, v₁, e'.toPath.comp r⟩ := by
    rw [TotalPath.ofHom_def]; exact TotalPath.mul?_mk r e'.toPath
  have hincoming_split : totalPathIncomingEdgeList
      (⟨w₁, v₁, e'.toPath.comp r⟩ : TotalPath (HDiagramVertex h P)) =
      totalPathIncomingEdgeList ⟨c, v₁, r⟩ ++ [⟨w₁, c, e'⟩] := by
    rw [totalPathIncomingEdgeList_mul? hmul_split, totalPathIncomingEdgeList_ofHom]
  obtain ⟨μ₂, b_s, hμ₂_blue, hmul_s, hμ₂_alt, hμ₂_red, hμ₂_head, hμ₂_last⟩ :
      ∃ μ₂ b_s : TotalPath (HDiagramVertex h P),
        IsBluePath b_s ∧ μ₂.mul? b_s = some ⟨w₁, v₁, e'.toPath.comp r⟩ ∧
        IsAlternatingPath μ₂ ∧ redEdgeCount μ₂ = m ∧
        (colorList μ₂).head? = some .red ∧ (colorList μ₂).getLast? = some .red := by
    cases he' : e'.color with
    | red =>
      refine ⟨⟨w₁, v₁, e'.toPath.comp r⟩, TotalPath.nil w₁, isBluePath_nil w₁,
        TotalPath.mul?_nil _, hμ₁_alt, hμ₁_red, hμ₁_head, ?_⟩
      simp [colorList, hincoming_split, he']
    | blue =>
      have hblue_e' : IsBluePath (TotalPath.ofHom e') := (isBluePath_ofHom e').mpr he'
      obtain ⟨hr_alt, _, hiface⟩ := (isAlternatingPath_mul? hmul_split).mp hμ₁_alt
      have hr_red : redEdgeCount ⟨c, v₁, r⟩ = m := by
        have hcnt := redEdgeCount_mul? hmul_split
        rw [redEdgeCount_ofHom, ite_eq_right_iff.mpr (by simp [he']), Nat.add_zero] at hcnt
        exact hcnt.symm.trans hμ₁_red
      have hr_ne :
          totalPathIncomingEdgeList (⟨c, v₁, r⟩ : TotalPath (HDiagramVertex h P)) ≠ [] := by
        intro hempty
        have hz : redEdgeCount (⟨c, v₁, r⟩ : TotalPath (HDiagramVertex h P)) = 0 := by
          simp [redEdgeCount_def, hempty]
        omega
      have hr_head : (colorList ⟨c, v₁, r⟩).head? = some .red := by
        rw [colorList, hincoming_split, List.map_append,
          List.head?_append_of_ne_nil _ (mt List.map_eq_nil_iff.mp hr_ne)] at hμ₁_head
        exact hμ₁_head
      have hr_last : (colorList ⟨c, v₁, r⟩).getLast? = some .red := by
        have hg_mem : (totalPathIncomingEdgeList
            (⟨c, v₁, r⟩ : TotalPath (HDiagramVertex h P))).getLast hr_ne ∈
            (totalPathIncomingEdgeList (⟨c, v₁, r⟩ : TotalPath (HDiagramVertex h P))).getLast? :=
          List.getLast?_eq_some_getLast hr_ne
        have he'_mem : (⟨w₁, c, e'⟩ : Quiver.Total (HDiagramVertex h P)) ∈
            (totalPathIncomingEdgeList (TotalPath.ofHom e')).head? := by simp
        have hne_col := hiface _ hg_mem _ he'_mem
        have hcol_red : ((totalPathIncomingEdgeList
            (⟨c, v₁, r⟩ : TotalPath (HDiagramVertex h P))).getLast hr_ne).hom.color = .red := by
          dsimp only at hne_col; rw [he'] at hne_col; exact EdgeColor.ne_blue_iff.mp hne_col
        rw [colorList, List.getLast?_map, List.getLast?_eq_some_getLast hr_ne, Option.map_some,
          hcol_red]
      exact ⟨⟨c, v₁, r⟩, TotalPath.ofHom e', hblue_e', hmul_split, hr_alt, hr_red, hr_head,
        hr_last⟩
  have hlen : μ₂.2.2.length = 2 * m - 1 := by
    have hcnt : redCount (colorList μ₂) = m := (redCount_colorList μ₂).trans hμ₂_red
    have hclen := red_head_last_of_length_two_mul_sub_one (isChain_colorList_iff.mpr hμ₂_alt)
      (hcnt ▸ hm) hμ₂_head hμ₂_last
    rw [length_colorList, hcnt] at hclen
    exact hclen
  exact ⟨b_r, μ₂, b_s, ⟨w₁, v₁, e'.toPath.comp r⟩, hbr_blue, hμ₂_blue, hmul_s, hmul_r,
    hμ₂_alt, hμ₂_red, hlen⟩

/-- For `1 ≤ m`, global periodicity `m` is equivalent to the condition restricted to alternating
paths of length `2 * m - 1` containing `m` red edges. -/
theorem hasGlobalPeriodicity_iff_length_two_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    HasGlobalPeriodicity h P m ↔
      ∀ μ : TotalPath (HDiagramVertex h P),
        IsAlternatingPath μ → redEdgeCount μ = m → μ.2.2.length = 2 * m - 1 →
          ∃ μ' : TotalPath (HDiagramVertex h P), IsBluePath μ' ∧ μ'.1 = μ.1 ∧ μ'.2.1 = μ.2.1 := by
  refine ⟨fun hglob μ hμ hred _ ↦ hglob μ hμ hred, fun hshort μ hμ hred ↦ ?_⟩
  obtain ⟨b_r, μ₂, b_s, mid, hbr_blue, hbs_blue, hmul_s, hmul_r, hμ₂_alt, hμ₂_red, hμ₂_len⟩ :=
    trim_blue_ends hμ hm hred
  obtain ⟨μ₂', hμ₂'_blue, hμ₂'_fst, hμ₂'_snd⟩ := hshort μ₂ hμ₂_alt hμ₂_red hμ₂_len
  obtain ⟨hbs_eq, hmid_eq⟩ := TotalPath.mul?_eq_some_iff.mp hmul_s
  obtain ⟨hbr_eq, -⟩ := TotalPath.mul?_eq_some_iff.mp hmul_r
  have hbs_eq' : b_s.2.1 = μ₂'.1 := hbs_eq.trans hμ₂'_fst.symm
  let mid' : TotalPath (HDiagramVertex h P) := ⟨b_s.1, μ₂'.2.1, (hbs_eq' ▸ b_s.2.2).comp μ₂'.2.2⟩
  have hmul_s' : μ₂'.mul? b_s = some mid' := totalPath_mul?_of_eq hbs_eq'
  have hmid'_blue : IsBluePath mid' := (isBluePath_mul? hmul_s').mpr ⟨hμ₂'_blue, hbs_blue⟩
  have hbr_eq' : mid'.2.1 = b_r.1 := by
    change μ₂'.2.1 = b_r.1
    rw [hμ₂'_snd, ← hbr_eq, hmid_eq]
  let μ' : TotalPath (HDiagramVertex h P) := ⟨mid'.1, b_r.2.1, (hbr_eq' ▸ mid'.2.2).comp b_r.2.2⟩
  have hmul_r' : b_r.mul? mid' = some μ' := totalPath_mul?_of_eq hbr_eq'
  have hμ'_blue : IsBluePath μ' := (isBluePath_mul? hmul_r').mpr ⟨hbr_blue, hmid'_blue⟩
  have hsnd_of_mul : ∀ {x y z : TotalPath (HDiagramVertex h P)},
      x.mul? y = some z → z.2.1 = x.2.1 := by
    intro x y z h
    obtain ⟨_, rfl⟩ := TotalPath.mul?_eq_some_iff.mp h
    rfl
  refine ⟨μ', hμ'_blue, ?_, ?_⟩
  · exact (TotalPath.fst_of_mul?_eq_some hmul_r').trans
      ((TotalPath.fst_of_mul?_eq_some hmul_s').trans
        ((TotalPath.fst_of_mul?_eq_some hmul_s).symm.trans
          (TotalPath.fst_of_mul?_eq_some hmul_r).symm))
  · exact (hsnd_of_mul hmul_r').trans (hsnd_of_mul hmul_r).symm

end AlternatingLength

/-! ### 3. Main theorem: global periodicity of `h` vs. global periodicity of `(F, D)` -/

section Forward
variable {X : Type u} [TopologicalSpace X]
variable {h : X ≃ₜ X} {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}

private theorem hasGlobalPeriodicity_of_pow_eq_one (hstep : ∀ n : ℕ, P (n + 1) ≤ P n)
    {m : ℕ} (hm : h ^ m = 1) : HasGlobalPeriodicity h P m := by
  intro μ hμ hred
  obtain ⟨ε, hε, hpart⟩ := part_le_zpow_of_isAlternatingPath hμ
  have hzpow : h ^ (ε * (redEdgeCount μ : ℤ)) = 1 := by
    rw [hred]
    rcases hε with rfl | rfl
    · rw [one_mul, zpow_natCast, hm]
    · rw [neg_one_mul, zpow_neg, zpow_natCast, hm, inv_one]
  have hle_part : μ.1.part ≤ μ.2.1.part := by
    rw [hzpow] at hpart
    change μ.1.part ≤ clopensOrderIso (Homeomorph.refl X) μ.2.1.part at hpart
    rwa [clopensOrderIso_refl, OrderIso.refl_apply] at hpart
  have hle_lvl : μ.2.1.level ≤ μ.1.level := by
    have := level_add_length_totalPath μ; omega
  obtain ⟨μ', hs, hr, hblue⟩ := (exists_bluePath_iff hstep).mpr ⟨hle_lvl, hle_part⟩
  exact ⟨μ', hblue, hs, hr⟩

end Forward

section MainTheorem
variable {X : Type u} [MetricSpace X] [Nonempty X]
variable {h : X ≃ₜ X} {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}

private theorem exists_alternating_odd_path_from (hP : IsHRefinedPartitionSeq h P) :
    ∀ (k : ℕ) (b : ℕ), Even b → ∀ (u : HDiagramVertex h P),
      u.level = b + (2 * k + 1) →
      ∃ μ : TotalPath (HDiagramVertex h P),
        μ.1 = u ∧ μ.2.1.level = b ∧ IsAlternatingPath μ ∧ redEdgeCount μ = k + 1 ∧
        (∀ g ∈ (totalPathIncomingEdgeList μ).head?, g.hom.color = .red) ∧
        (∀ y : X, y ∈ u.part → (h ^ (-((k + 1 : ℕ) : ℤ))) y ∈ μ.2.1.part) := by
  intro k; induction k with
  | zero =>
    intro b hb u hu
    have hu1 : 1 ≤ u.level := by omega
    let f₀ := uniqueRedOutgoing hP.le_wedge_map hu1
    have hf₀_lvl' : f₀.right.level = u.level - 1 :=
      uniqueRedOutgoing_right_level hP.le_wedge_map hu1
    have hf₀_lvl : u.level = f₀.right.level + 1 := by omega
    have hf₀_part :
        u.part ≤ clopensOrderIso (h ^ ((-1 : ℤ) ^ f₀.right.level)) f₀.right.part := by
      have ht : u.part ≤ clopensOrderIso (h ^ ((-1 : ℤ) ^ (u.level - 1))) f₀.right.part :=
        le_uniqueRedOutgoing_target hP.le_wedge_map hu1
      rw [← hf₀_lvl'] at ht; exact ht
    let fHom : u ⟶ f₀.right := redHom hf₀_lvl hf₀_part
    have hv_lvl : f₀.right.level = b := by omega
    have hfHom_red : fHom.color = .red := redHom_color hf₀_lvl hf₀_part
    refine ⟨TotalPath.ofHom fHom, TotalPath.ofHom_fst fHom,
      (congrArg HDiagramVertex.level (TotalPath.ofHom_snd_fst fHom)).trans hv_lvl,
      isAlternatingPath_ofHom fHom, by rw [redEdgeCount_ofHom, hfHom_red]; rfl, ?_, ?_⟩
    · intro g hg
      rw [totalPathIncomingEdgeList_ofHom, List.head?_singleton, Option.mem_some_iff] at hg
      rw [← hg]; exact hfHom_red
    · intro y hy
      have hsymm : clopensOrderIso h.symm u.part ≤ f₀.right.part :=
        red_symm_image_le_of_even fHom (hv_lvl ▸ hb) hfHom_red
      have hy' : h.symm y ∈ clopensOrderIso h.symm u.part :=
        mem_clopensOrderIso_iff.mpr (by simpa using hy)
      rw [TotalPath.ofHom_snd_fst]
      exact hsymm hy'
  | succ k ih =>
    intro b hb u hu
    have hu' : u.level = (b + 2) + (2 * k + 1) := by omega
    obtain ⟨μ₀, hμ₀_fst, hμ₀_lvl, hμ₀_alt, hμ₀_red, hμ₀_head, hμ₀_mem⟩ :=
      ih (b + 2) (hb.add even_two) u hu'
    obtain ⟨w₀, v₀, p₀⟩ := μ₀
    dsimp only at hμ₀_fst hμ₀_lvl
    have hv₀1 : 1 ≤ v₀.level := by omega
    let g₁ := uniqueBlueOutgoing hP.toIsRefinedPartitionSeq.step_le hv₀1
    have hg₁_lvl' : g₁.right.level = v₀.level - 1 :=
      uniqueBlueOutgoing_right_level hP.toIsRefinedPartitionSeq.step_le hv₀1
    have hg₁_lvl : v₀.level = g₁.right.level + 1 := by omega
    let eHom : v₀ ⟶ g₁.right :=
      blueHom hg₁_lvl (le_uniqueBlueOutgoing_right_part hP.toIsRefinedPartitionSeq.step_le hv₀1)
    have hw₁1 : 1 ≤ g₁.right.level := by omega
    let g₂ := uniqueRedOutgoing hP.le_wedge_map hw₁1
    have hg₂_lvl' : g₂.right.level = g₁.right.level - 1 :=
      uniqueRedOutgoing_right_level hP.le_wedge_map hw₁1
    have hg₂_lvl : g₁.right.level = g₂.right.level + 1 := by omega
    have hg₂_part : g₁.right.part ≤
        clopensOrderIso (h ^ ((-1 : ℤ) ^ g₂.right.level)) g₂.right.part := by
      have ht : g₁.right.part ≤
          clopensOrderIso (h ^ ((-1 : ℤ) ^ (g₁.right.level - 1))) g₂.right.part :=
        le_uniqueRedOutgoing_target hP.le_wedge_map hw₁1
      rw [← hg₂_lvl'] at ht; exact ht
    let fHom : g₁.right ⟶ g₂.right := redHom hg₂_lvl hg₂_part
    have hv₁_lvl : g₂.right.level = b := by omega
    have heHom_blue : eHom.color = .blue := blueHom_color _ _
    have hfHom_red : fHom.color = .red := redHom_color _ _
    have halt₁ :
        IsAlternatingPath (⟨w₀, g₁.right, p₀.cons eHom⟩ : TotalPath (HDiagramVertex h P)) :=
      (isAlternatingPath_cons p₀ eHom).mpr ⟨hμ₀_alt, fun g hg ↦ by
        rw [hμ₀_head g hg, heHom_blue]; exact EdgeColor.blue_ne_red⟩
    have halt₂ : IsAlternatingPath
        (⟨w₀, g₂.right, (p₀.cons eHom).cons fHom⟩ : TotalPath (HDiagramVertex h P)) :=
      (isAlternatingPath_cons (p₀.cons eHom) fHom).mpr ⟨halt₁, fun g hg ↦ by
        rw [totalPathIncomingEdgeList_mk, Quiver.Path.toTotalList_cons, List.reverse_append,
          List.reverse_singleton, List.singleton_append, List.head?_cons,
          Option.mem_some_iff] at hg
        rw [← hg, hfHom_red, heHom_blue]; exact EdgeColor.red_ne_blue⟩
    have hmul₁ : TotalPath.mul? (TotalPath.ofHom eHom) ⟨w₀, v₀, p₀⟩ =
        some ⟨w₀, g₁.right, p₀.cons eHom⟩ := by
      rw [TotalPath.ofHom_def]; exact TotalPath.mul?_mk eHom.toPath p₀
    have hmul₂ : TotalPath.mul? (TotalPath.ofHom fHom) ⟨w₀, g₁.right, p₀.cons eHom⟩ =
        some ⟨w₀, g₂.right, (p₀.cons eHom).cons fHom⟩ := by
      rw [TotalPath.ofHom_def]; exact TotalPath.mul?_mk fHom.toPath (p₀.cons eHom)
    have hred₂ : redEdgeCount
        (⟨w₀, g₂.right, (p₀.cons eHom).cons fHom⟩ : TotalPath (HDiagramVertex h P)) =
        (k + 1) + 1 := by
      rw [redEdgeCount_mul? hmul₂, redEdgeCount_mul? hmul₁, redEdgeCount_ofHom,
        redEdgeCount_ofHom, ite_eq_left_iff.mpr (fun hne ↦ (hne hfHom_red).elim),
        ite_eq_right_iff.mpr (by simp [heHom_blue]), hμ₀_red]; ring
    refine ⟨⟨w₀, g₂.right, (p₀.cons eHom).cons fHom⟩, hμ₀_fst, hv₁_lvl, halt₂, hred₂, ?_, ?_⟩
    · intro g hg
      rw [totalPathIncomingEdgeList_mk, Quiver.Path.toTotalList_cons, List.reverse_append,
        List.reverse_singleton, List.singleton_append, List.head?_cons,
        Option.mem_some_iff] at hg
      rw [← hg]; exact hfHom_red
    · intro y hy
      have hy0 : (h ^ (-((k + 1 : ℕ) : ℤ))) y ∈ v₀.part := hμ₀_mem y hy
      have hy1 : (h ^ (-((k + 1 : ℕ) : ℤ))) y ∈ g₁.right.part :=
        eHom.le_part_of_blue heHom_blue hy0
      have hsymm : clopensOrderIso h.symm g₁.right.part ≤ g₂.right.part :=
        red_symm_image_le_of_even fHom (hv₁_lvl ▸ hb) hfHom_red
      have hy2 : h.symm ((h ^ (-((k + 1 : ℕ) : ℤ))) y) ∈ g₂.right.part :=
        hsymm (mem_clopensOrderIso_iff.mpr (by simpa using hy1))
      have hpow : h.symm ((h ^ (-((k + 1 : ℕ) : ℤ))) y) =
          (h ^ (-(((k + 1 : ℕ) + 1 : ℕ) : ℤ))) y := by
        change (h⁻¹ * (h ^ (-((k + 1 : ℕ) : ℤ)))) y = _
        rw [← zpow_neg_one, ← zpow_add]
        congr 2; push_cast; ring
      rwa [← hpow]

private theorem pow_eq_one_of_hasGlobalPeriodicity (hP : IsHRefinedPartitionSeq h P)
    {m : ℕ} (hglob : HasGlobalPeriodicity h P m) : h ^ m = 1 := by
  rcases m with _ | k
  · exact pow_zero h
  · have hfix : ∀ x : X, (h ^ (-((k + 1 : ℕ) : ℤ))) x = x := by
      intro x
      have hmem_all : ∀ j : ℕ, (h ^ (-((k + 1 : ℕ) : ℤ))) x ∈ Clopens.partOf (P j) x := by
        have hmem_even :
            ∀ n : ℕ, (h ^ (-((k + 1 : ℕ) : ℤ))) x ∈ Clopens.partOf (P (2 * n)) x := by
          intro n
          let N := 2 * n + (2 * k + 1)
          let u : HDiagramVertex h P :=
            ⟨N, Clopens.partOf (P N) x, Clopens.partOf_mem_parts (P N) x⟩
          obtain ⟨μ, hμ_fst, hμ_lvl, hμ_alt, hμ_red, -, hμ_mem⟩ :=
            exists_alternating_odd_path_from hP k (2 * n) (even_two_mul n) u rfl
          have hx_u : x ∈ u.part := Clopens.mem_partOf (P N) x
          have hy_in : (h ^ (-((k + 1 : ℕ) : ℤ))) x ∈ μ.2.1.part := hμ_mem x (hμ_fst ▸ hx_u)
          obtain ⟨μ', hμ'_blue, hμ'_fst, hμ'_snd⟩ := hglob μ hμ_alt hμ_red
          have hx_in : x ∈ μ.2.1.part :=
            hμ'_snd ▸ part_le_of_isBluePath hμ'_blue (hμ'_fst ▸ hμ_fst ▸ hx_u)
          have hpart_mem : μ.2.1.part ∈ (P (2 * n)).parts := by
            rw [← hμ_lvl]; exact μ.2.1.part_mem
          have hpart_eq : μ.2.1.part = Clopens.partOf (P (2 * n)) x :=
            ((Clopens.partOf_eq_iff hpart_mem).mpr hx_in).symm
          exact hpart_eq ▸ hy_in
        intro j
        exact Clopens.partOf_le_partOf_of_le
          (hP.toIsRefinedPartitionSeq.antitone (by omega : j ≤ 2 * j)) x (hmem_even j)
      have hmem_iInter :
          (h ^ (-((k + 1 : ℕ) : ℤ))) x ∈ ⋂ j : ℕ, (Clopens.partOf (P j) x : Set X) :=
        Set.mem_iInter.mpr hmem_all
      rw [hP.toIsRefinedPartitionSeq.iInter_partOf_eq_singleton x,
        Set.mem_singleton_iff] at hmem_iInter
      exact hmem_iInter
    have hinv : (h ^ (k + 1))⁻¹ = 1 := by
      rw [← zpow_natCast, ← zpow_neg]
      exact Homeomorph.ext hfix
    exact inv_eq_one.mp hinv

/-- For an $h$-refined partition sequence `P` on a non-empty metric space `X`, `h ^ m = 1` if and
only if the associated $h$-diagram has global periodicity `m`. -/
theorem pow_eq_one_iff_hasGlobalPeriodicity (hP : IsHRefinedPartitionSeq h P) (m : ℕ) :
    h ^ m = 1 ↔ HasGlobalPeriodicity h P m :=
  ⟨hasGlobalPeriodicity_of_pow_eq_one hP.toIsRefinedPartitionSeq.step_le,
    pow_eq_one_of_hasGlobalPeriodicity hP⟩

/-- Equivalent orientation of `pow_eq_one_iff_hasGlobalPeriodicity`:
`HasGlobalPeriodicity h P m ↔ h ^ m = 1`. -/
theorem hasGlobalPeriodicity_iff_pow_eq_one (hP : IsHRefinedPartitionSeq h P) (m : ℕ) :
    HasGlobalPeriodicity h P m ↔ h ^ m = 1 :=
  (pow_eq_one_iff_hasGlobalPeriodicity hP m).symm

end MainTheorem

/-! ### 4. Concrete non-vacuous benchmark witnesses on `Bool` -/

section BoolWitness

/-- The bit-flip involution `boolNotHomeomorph` on `Bool` is non-trivial:
`boolNotHomeomorph ^ 1 ≠ 1`. -/
theorem boolNotHomeomorph_pow_one_ne_one : boolNotHomeomorph ^ 1 ≠ 1 := by
  let _ : MetricSpace Bool := boolDiscreteMetric
  obtain ⟨_, _, hne, _⟩ := exists_two_part_isRefinedPartitionSeq_boolNot
  rw [pow_one]
  exact hne

/-- The bit-flip involution `boolNotHomeomorph` on `Bool` has order dividing `2`:
`boolNotHomeomorph ^ 2 = 1`. -/
theorem boolNotHomeomorph_sq_eq_one : boolNotHomeomorph ^ 2 = 1 := by
  have hne : boolNotHomeomorph ≠ Homeomorph.refl Bool := by
    rw [← pow_one boolNotHomeomorph]
    exact boolNotHomeomorph_pow_one_ne_one
  have hfalse : boolNotHomeomorph false = true := by
    by_contra hf
    have hf' : boolNotHomeomorph false = false := Bool.eq_false_iff.mpr hf
    have ht' : boolNotHomeomorph true = true := by
      cases ht : boolNotHomeomorph true with
      | true => rfl
      | false => exact Bool.noConfusion (boolNotHomeomorph.injective (ht.trans hf'.symm))
    exact hne (Homeomorph.ext fun b ↦ by cases b <;> assumption)
  have htrue : boolNotHomeomorph true = false := by
    cases ht : boolNotHomeomorph true with
    | false => rfl
    | true => exact Bool.noConfusion (boolNotHomeomorph.injective (hfalse.trans ht.symm))
  rw [pow_two]
  refine Homeomorph.ext fun b ↦ ?_
  change boolNotHomeomorph (boolNotHomeomorph b) = b
  cases b
  · rw [hfalse, htrue]
  · rw [htrue, hfalse]

/-- Positive benchmark witness: for any `boolNotHomeomorph`-refined partition sequence `P` on
`Bool`, the $h$-diagram has global periodicity `2`. -/
theorem hasGlobalPeriodicity_boolNot_two
    {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens Bool)}
    (hP : let _ : MetricSpace Bool := boolDiscreteMetric
      IsHRefinedPartitionSeq boolNotHomeomorph P) :
    HasGlobalPeriodicity boolNotHomeomorph P 2 := by
  let _ : MetricSpace Bool := boolDiscreteMetric
  exact (pow_eq_one_iff_hasGlobalPeriodicity hP 2).mp boolNotHomeomorph_sq_eq_one

/-- Negative benchmark witness: for any `boolNotHomeomorph`-refined partition sequence `P` on
`Bool`, the $h$-diagram does not have global periodicity `1`. -/
theorem not_hasGlobalPeriodicity_boolNot_one
    {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens Bool)}
    (hP : let _ : MetricSpace Bool := boolDiscreteMetric
      IsHRefinedPartitionSeq boolNotHomeomorph P) :
    ¬ HasGlobalPeriodicity boolNotHomeomorph P 1 := by
  let _ : MetricSpace Bool := boolDiscreteMetric
  rw [hasGlobalPeriodicity_iff_pow_eq_one hP 1]
  exact boolNotHomeomorph_pow_one_ne_one

/-- Concrete non-vacuous benchmark witness on `Bool` combining `IsHRefinedPartitionSeq`, global
periodicity `2`, and failure of global periodicity `1`. -/
theorem exists_boolNot_globalPeriodicity_witness :
    let _ : MetricSpace Bool := boolDiscreteMetric
    ∃ P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens Bool),
      IsHRefinedPartitionSeq boolNotHomeomorph P ∧
      HasGlobalPeriodicity boolNotHomeomorph P 2 ∧
      ¬ HasGlobalPeriodicity boolNotHomeomorph P 1 := by
  let _ : MetricSpace Bool := boolDiscreteMetric
  obtain ⟨Q, -, -, hQref⟩ := exists_two_part_isRefinedPartitionSeq_boolNot
  exact ⟨fun _ ↦ Q, hQref, hasGlobalPeriodicity_boolNot_two hQref,
    not_hasGlobalPeriodicity_boolNot_one hQref⟩

end BoolWitness

end Papers.arxiv_2603_14540
