module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Jun Chang, Yi-Xuan Lee, Meng-Tsung Tsai,
   "Local Certification of Vertex and Edge Connectivity", arXiv:2607.13677,
   https://arxiv.org/abs/2607.13677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13677.PlanarRing

/-!
# 5-Vertex-Connectivity of the 5-Layer Ring Graph `ring5Graph L`

Proves `isVertexConnected_five_ring5Graph`: for every `L ≥ 8`, `ring5Graph hL` is
`5`-vertex-connected.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

/-! ### 4. 5-Vertex-Connectivity of `ring5Graph L` (`8 ≤ L`) -/

section Ring5Connectivity

/-- On a cycle `Fin n` (`n ≥ 3`), any nonempty proper subset `A` with `A.card ≤ n - 2` has at least
`2` distinct boundary vertices outside `A` adjacent to `A`. -/
private lemma cycle_boundary_ge_two {n : ℕ} (hn : 3 ≤ n) {A : Finset (Fin n)}
    (hne : A.Nonempty) (hcard : A.card + 2 ≤ n) :
    2 ≤ (Finset.univ.filter fun y : Fin n ↦
      y ∉ A ∧ (finNext (by omega) y ∈ A ∨ finPrev (by omega) y ∈ A)).card := by
  let B := Finset.univ.filter fun y : Fin n ↦
    y ∉ A ∧ (finNext (by omega) y ∈ A ∨ finPrev (by omega) y ∈ A)
  -- Find a vertex in `A` whose successor is outside `A`, and one whose predecessor is outside `A`.
  have hex_next : ∃ a ∈ A, finNext (by omega) a ∉ A := by
    by_contra hall; push Not at hall
    obtain ⟨a₀, ha₀⟩ := hne
    have hiter : ∀ k : ℕ, (finNext (by omega))^[k] a₀ ∈ A := fun k ↦ by
      induction k with
      | zero => exact ha₀
      | succ k ih => rw [Function.iterate_succ_apply']; exact hall _ ih
    have hall_in : Finset.univ ⊆ A := fun x _ ↦ by
      have hk : (finNext (by omega))^[(x.1 + n - a₀.1) % n] a₀ = x := by
        have hval : ∀ m : ℕ, ((finNext (by omega))^[m] a₀).1 = (a₀.1 + m) % n := fun m ↦ by
          induction m with
          | zero => simp [Nat.mod_eq_of_lt a₀.2]
          | succ m ih =>
            rw [Function.iterate_succ_apply']; simp only [finNext_val]; rw [ih]
            rw [Nat.add_mod ((a₀.1 + m) % n) 1, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        apply Fin.ext; rw [hval]
        rw [Nat.add_mod a₀.1 ((x.1 + n - a₀.1) % n), Nat.mod_mod, ← Nat.add_mod,
          show a₀.1 + (x.1 + n - a₀.1) = x.1 + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt x.2]
      exact hk ▸ hiter _
    have := Finset.card_le_card hall_in
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨a₁, ha₁A, ha₁_out⟩ := hex_next
  let b₁ := finNext (by omega) a₁
  have hb₁B : b₁ ∈ B := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ha₁_out, Or.inr (by dsimp [b₁]; rw [finPrev_finNext]; exact ha₁A)⟩
  -- Walk backwards from `a₁` until exiting `A` at some `b₂ ∉ A`.
  have hex_prev : ∃ a ∈ A, finPrev (by omega) a ∉ A := by
    by_contra hall; push Not at hall
    have hiter : ∀ k : ℕ, (finPrev (by omega))^[k] a₁ ∈ A := fun k ↦ by
      induction k with
      | zero => exact ha₁A
      | succ k ih => rw [Function.iterate_succ_apply']; exact hall _ ih
    have hcompl_eq : b₁ ∈ A := by
      have hk : (finPrev (by omega))^[n - 1] a₁ = b₁ := by
        have hval : ∀ m : ℕ, (finNext (by omega))^[m] ((finPrev (by omega))^[m] a₁) = a₁ := by
          intro m; induction m with
          | zero => rfl
          | succ m ih =>
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply', finNext_finPrev, ih]
        have hnext_inj : Function.Injective ((finNext (by omega : 0 < n))^[n - 1]) :=
          (finNext_injective (by omega)).iterate (n - 1)
        apply hnext_inj
        rw [hval (n - 1)]
        have h1 : (finNext (by omega : 0 < n))^[n - 1] b₁ =
            (finNext (by omega : 0 < n))^[n] a₁ := by
          dsimp only [b₁]
          rw [← Function.iterate_succ_apply (finNext (by omega : 0 < n)) (n - 1) a₁,
            show (n - 1).succ = n by omega]
        rw [h1]
        have hval2 : ∀ m : ℕ, ((finNext (by omega : 0 < n))^[m] a₁).1 = (a₁.1 + m) % n := fun m ↦ by
          induction m with
          | zero => simp [Nat.mod_eq_of_lt a₁.2]
          | succ m ih =>
            rw [Function.iterate_succ_apply']; simp only [finNext_val]; rw [ih]
            rw [Nat.add_mod ((a₁.1 + m) % n) 1, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        apply Fin.ext; rw [hval2, Nat.add_mod_right, Nat.mod_eq_of_lt a₁.2]
      exact hk ▸ hiter (n - 1)
    exact ha₁_out hcompl_eq
  obtain ⟨a₂, ha₂A, ha₂_out⟩ := hex_prev
  let b₂ := finPrev (by omega) a₂
  have hb₂B : b₂ ∈ B := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ha₂_out, Or.inl (by dsimp [b₂]; rw [finNext_finPrev]; exact ha₂A)⟩
  by_cases hne12 : b₁ ≠ b₂
  · calc 2 = ({b₁, b₂} : Finset (Fin n)).card := (Finset.card_pair hne12).symm
      _ ≤ B.card := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hb₁B,
          Finset.singleton_subset_iff.mpr hb₂B⟩)
  · -- If `b₁ = b₂`, then `Aᶜ` has ≥ 2 elements so some element of `Aᶜ \ {b₁}` exists,
    -- hence stepping forward from `b₁` exits `{b₁}` into another boundary vertex.
    push Not at hne12
    have hcomp_card : 2 ≤ (Finset.univ \ A).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    have hex_other : ∃ z : Fin n, z ∉ A ∧ z ≠ b₁ := by
      by_contra hall; push Not at hall
      have hsub : Finset.univ \ A ⊆ {b₁} := fun z hz ↦
        Finset.mem_singleton.mpr (hall z (Finset.mem_sdiff.mp hz).2)
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this; omega
    obtain ⟨z, hzA, hzb1⟩ := hex_other
    -- Walk backward from `z` until hitting `A`; the last vertex before hitting `A` is in `B`.
    have hex_hit : ∃ k : ℕ, (finPrev (by omega))^[k] z ∈ A := by
      have hval : ∀ m : ℕ, ((finPrev (by omega))^[m] z).1 = (z.1 + n - m % n) % n := fun m ↦ by
        induction m with
        | zero => simp [Nat.mod_eq_of_lt z.2]
        | succ m ih =>
          rw [Function.iterate_succ_apply']; simp only [finPrev_val]; rw [ih]
          have hmlt : m % n < n := Nat.mod_lt m (by omega)
          by_cases hm : m % n + 1 < n
          · have hm1 : (m + 1) % n = m % n + 1 := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hm]
            rw [hm1,
              show (z.1 + n - m % n) % n + n - 1 = (z.1 + n - m % n) % n + (n - 1) by omega,
              Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have h1 : z.1 + n - m % n + (n - 1) = (z.1 + n - (m % n + 1)) + n := by omega
            rw [h1, Nat.add_mod_right]
          · have hm_eq : m % n + 1 = n := by omega
            have hm1 : (m + 1) % n = 0 := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), hm_eq, Nat.mod_self]
            rw [hm1, Nat.sub_zero,
              show (z.1 + n - m % n) % n + n - 1 = (z.1 + n - m % n) % n + (n - 1) by omega,
              Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have h1 : z.1 + n - m % n + (n - 1) = z.1 + n := by omega
            rw [h1]
      refine ⟨(z.1 + n - a₁.1) % n, ?_⟩
      have heq : (finPrev (by omega))^[(z.1 + n - a₁.1) % n] z = a₁ := by
        apply Fin.ext; rw [hval]
        have hlt : (z.1 + n - a₁.1) % n < n := Nat.mod_lt _ (by omega)
        rw [Nat.mod_eq_of_lt hlt]
        by_cases hza : a₁.1 ≤ z.1
        · have hmod : (z.1 + n - a₁.1) % n = z.1 - a₁.1 := by
            rw [show z.1 + n - a₁.1 = (z.1 - a₁.1) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [hmod, show z.1 + n - (z.1 - a₁.1) = a₁.1 + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt a₁.2]
        · have hmod : (z.1 + n - a₁.1) % n = z.1 + n - a₁.1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod, show z.1 + n - (z.1 + n - a₁.1) = a₁.1 by omega, Nat.mod_eq_of_lt a₁.2]
      rw [heq]; exact ha₁A
    classical
    let k := Nat.find hex_hit
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      have hspec : (finPrev (by omega))^[k] z ∈ A := Nat.find_spec hex_hit
      rw [hk_eq] at hspec; exact hzA hspec
    let b₃ := (finPrev (by omega))^[k - 1] z
    have hb₃_notA : b₃ ∉ A := Nat.find_min hex_hit (by omega)
    have hb₃_prevA : finPrev (by omega) b₃ ∈ A := by
      dsimp only [b₃]
      rw [← Function.iterate_succ_apply' (finPrev (by omega)) (k - 1) z,
        show (k - 1).succ = k by omega]
      exact Nat.find_spec hex_hit
    have hb₃B : b₃ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₃_notA, Or.inr hb₃_prevA⟩
    by_cases hne13 : b₁ ≠ b₃
    · calc 2 = ({b₁, b₃} : Finset (Fin n)).card := (Finset.card_pair hne13).symm
        _ ≤ B.card := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hb₁B,
            Finset.singleton_subset_iff.mpr hb₃B⟩)
    · -- Wait: `b₁ = b₃` means `z` reached `b₁` without hitting `A`, and `b₁ = b₂ = finPrev a₂`,
      -- so `finNext b₁ = a₂ ∈ A` AND `finPrev b₁ = a₁ ∈ A`!
      -- Thus `b₃ = b₁` cannot happen if `k ≥ 2` since `finNext b₃` would be outside `A`!
      push Not at hne13
      have hk1 : k = 1 := by
        by_contra hk2
        have hprev_out : (finPrev (by omega))^[k - 2] z ∉ A := Nat.find_min hex_hit (by omega)
        have hnext_b3 : finNext (by omega) b₃ = (finPrev (by omega))^[k - 2] z := by
          dsimp only [b₃]
          rw [show k - 1 = (k - 2) + 1 by omega, Function.iterate_succ_apply', finNext_finPrev]
        have ha2_eq : finNext (by omega) b₃ = a₂ := by
          rw [← hne13, hne12]; exact finNext_finPrev _ _
        exact hprev_out (hnext_b3 ▸ ha2_eq ▸ ha₂A)
      have hz_eq_b3 : z = b₃ := by dsimp [b₃]; rw [hk1]; rfl
      exact (hzb1 (hz_eq_b3.trans hne13.symm)).elim

/-- **5-Vertex-Connectivity of `ring5Graph L`**: for every `L ≥ 8`, `ring5Graph hL` is
`5`-vertex-connected. -/
theorem isVertexConnected_five_ring5Graph {L : ℕ} (hL : 8 ≤ L) :
    (ring5Graph (by omega : 3 ≤ L)).IsVertexConnected 5 := by
  classical
  have hL3 : 3 ≤ L := by omega
  let G := ring5Graph hL3
  rw [isVertexConnected_iff]
  refine ⟨?_, ?_⟩
  · rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, card_ring5V]
    exact_mod_cast (show 5 + 1 ≤ 8 * L by omega)
  · intro S hS_lt
    have hS_fin : S.Finite := Set.toFinite S
    let Sf : Finset (Ring5V L) := hS_fin.toFinset
    have hSf_mem : ∀ v, v ∈ Sf ↔ v ∈ S := fun v ↦ hS_fin.mem_toFinset
    have hSf_card : Sf.card ≤ 4 := by
      have h1 : (Sf.card : ℕ∞) < 5 := by
        rwa [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
      have h2 : Sf.card < 5 := by exact_mod_cast h1
      omega
    -- Step 1: One of the 5 vertex-disjoint cycles `C₀..C₄` is completely disjoint from `Sf`.
    let layerOf : Fin 5 → Finset (Ring5V L) := fun r ↦
      Finset.univ.filter fun v : Ring5V L ↦ v.layer = r
    have hdisj_layers : ∃ r : Fin 5, ∀ v : Ring5V L, v.layer = r → v ∉ S := by
      by_contra hall; push Not at hall
      have hcard_img : (Sf.image Ring5V.layer).card ≤ Sf.card := Finset.card_image_le
      have hsurj : Finset.univ ⊆ Sf.image Ring5V.layer := fun r _ ↦ by
        obtain ⟨v, hv_lay, hvS⟩ := hall r
        exact Finset.mem_image.mpr ⟨v, (hSf_mem v).mpr hvS, hv_lay⟩
      have h5 : 5 ≤ (Sf.image Ring5V.layer).card := by
        simpa using Finset.card_le_card hsurj
      omega
    obtain ⟨r₀, hr₀⟩ := hdisj_layers
    -- Helper: any two vertices in an intact layer are reachable in `G.induce Sᶜ`.
    have hlayer_conn : ∀ (r : Fin 5) (hr : ∀ v : Ring5V L, v.layer = r → v ∉ S),
        ∀ (u v : Ring5V L) (hu : u.layer = r) (hv : v.layer = r),
          (G.induce Sᶜ).Reachable ⟨u, hr u hu⟩ ⟨v, hr v hv⟩ := by
      intro r hr
      have hcyc : ∀ (n : ℕ) (hn : 0 < n) (f : Fin n → Ring5V L)
          (hlay : ∀ i, (f i).layer = r)
          (hadj : ∀ i, G.Adj (f i) (f (finNext hn i))),
          ∀ i j : Fin n,
            (G.induce Sᶜ).Reachable ⟨f i, hr _ (hlay i)⟩ ⟨f j, hr _ (hlay j)⟩ := by
        intro n hn f hlay hadj i j
        have hfrom0 : ∀ k : ℕ, (hk : k < n) →
            (G.induce Sᶜ).Reachable ⟨f ⟨0, hn⟩, hr _ (hlay _)⟩ ⟨f ⟨k, hk⟩, hr _ (hlay _)⟩ := by
          intro k; induction k with
          | zero => intro _; exact .rfl
          | succ k ih =>
            intro hk
            have hnext : finNext hn ⟨k, by omega⟩ = ⟨k + 1, hk⟩ :=
              Fin.ext (Nat.mod_eq_of_lt hk)
            have hstep : (G.induce Sᶜ).Adj ⟨f ⟨k, by omega⟩, hr _ (hlay _)⟩
                ⟨f ⟨k + 1, hk⟩, hr _ (hlay _)⟩ := hnext ▸ hadj ⟨k, by omega⟩
            exact (ih (by omega)).trans hstep.reachable
        exact (hfrom0 i.1 i.2).symm.trans (hfrom0 j.1 j.2)
      intro u v hu hv
      fin_cases r
      · rcases u with i | _ | _ | _ | _ <;> rcases v with i' | _ | _ | _ | _ <;>
          try (exfalso; simp at hu hv; done)
        exact hcyc L (by omega) Ring5V.l0 (fun _ ↦ rfl) (fun _ ↦ Or.inl rfl) i i'
      · rcases u with _ | j | _ | _ | _ <;> rcases v with _ | j' | _ | _ | _ <;>
          try (exfalso; simp at hu hv; done)
        exact hcyc (2 * L) (by omega) Ring5V.l1 (fun _ ↦ rfl) (fun _ ↦ Or.inl rfl) j j'
      · rcases u with _ | _ | j | _ | _ <;> rcases v with _ | _ | j' | _ | _ <;>
          try (exfalso; simp at hu hv; done)
        exact hcyc (2 * L) (by omega) Ring5V.l2 (fun _ ↦ rfl) (fun _ ↦ Or.inl rfl) j j'
      · rcases u with _ | _ | _ | j | _ <;> rcases v with _ | _ | _ | j' | _ <;>
          try (exfalso; simp at hu hv; done)
        exact hcyc (2 * L) (by omega) Ring5V.l3 (fun _ ↦ rfl) (fun _ ↦ Or.inl rfl) j j'
      · rcases u with _ | _ | _ | _ | i <;> rcases v with _ | _ | _ | _ | i' <;>
          try (exfalso; simp at hu hv; done)
        exact hcyc L (by omega) Ring5V.l4 (fun _ ↦ rfl) (fun _ ↦ Or.inl rfl) i i'
    -- Main contradiction: suppose some `v₀ ∉ S` cannot reach layer `r₀` in `G.induce Sᶜ`.
    -- Show every component `K` of `G.induce Sᶜ` meets layer `r₀`!
    have hcore : ∀ (r_int : Fin 5) (S' : Finset (Ring5V L)), S'.card ≤ 4 →
        (∀ v : Ring5V L, v.layer = r_int → v ∉ S') →
        ∀ (K : Finset (Ring5V L)), K.Nonempty → (∀ v ∈ K, v ∉ S') →
          (∀ u ∈ K, ∀ v : Ring5V L, G.Adj u v → v ∈ K ∨ v ∈ S') →
          (∀ v ∈ K, v.layer < r_int) → False := by
      intro r_int S' hS'_card hr_int K hKne hKS' hKclosed hKlt
      -- Pick the largest layer `t* < r_int` meeting `K`.
      let Tset : Finset (Fin 5) := K.image Ring5V.layer
      have hTne : Tset.Nonempty := hKne.image _
      let t_star : Fin 5 := Tset.max' hTne
      have ht_mem : t_star ∈ Tset := Finset.max'_mem Tset hTne
      obtain ⟨v_star, hv_star_K, hv_star_lay⟩ := Finset.mem_image.mp ht_mem
      have ht_lt : t_star < r_int := hv_star_lay ▸ hKlt v_star hv_star_K
      have hno_above : ∀ v ∈ K, v.layer ≤ t_star := fun v hv ↦
        Finset.le_max' Tset v.layer (Finset.mem_image_of_mem _ hv)
      -- Helper: any neighbor of `u ∈ K` at layer `t* + 1` must lie in `S'`.
      have hnb_in_S' : ∀ u ∈ K, ∀ w : Ring5V L, G.Adj u w → t_star < w.layer → w ∈ S' := by
        intro u hu w hadj hw_gt
        rcases hKclosed u hu w hadj with hwK | hwS'
        · exact absurd (hno_above w hwK) (not_le.mpr hw_gt)
        · exact hwS'
      -- Helper: if layer `t` has `S' ∩ layer t = ∅` and meets `K`, then all of `layer t` is in `K`.
      have hfull_layer : ∀ (r : Fin 5), (∀ v : Ring5V L, v.layer = r → v ∉ S') →
          (∃ v ∈ K, v.layer = r) → ∀ v : Ring5V L, v.layer = r → v ∈ K := by
        intro r hr ⟨v₁, hv₁K, hv₁lay⟩ v₂ hv₂lay
        have hreach : (G.induce (S' : Set (Ring5V L))ᶜ).Reachable
            ⟨v₁, hr v₁ hv₁lay⟩ ⟨v₂, hr v₂ hv₂lay⟩ := by
          -- Walk along cycle `r` avoiding `S'`
          have hcyc2 : ∀ (n : ℕ) (hn : 0 < n) (f : Fin n → Ring5V L)
              (hlay : ∀ i, (f i).layer = r)
              (hadj : ∀ i, G.Adj (f i) (f (finNext hn i))),
              ∀ i j : Fin n,
                (G.induce (S' : Set (Ring5V L))ᶜ).Reachable
                  ⟨f i, hr _ (hlay i)⟩ ⟨f j, hr _ (hlay j)⟩ := by
            intro n hn f hlay hadj i j
            have hfrom0 : ∀ k : ℕ, (hk : k < n) →
                (G.induce (S' : Set (Ring5V L))ᶜ).Reachable
                  ⟨f ⟨0, hn⟩, hr _ (hlay _)⟩ ⟨f ⟨k, hk⟩, hr _ (hlay _)⟩ := by
              intro k; induction k with
              | zero => intro _; exact .rfl
              | succ k ih =>
                intro hk
                have hnext : finNext hn ⟨k, by omega⟩ = ⟨k + 1, hk⟩ :=
                  Fin.ext (Nat.mod_eq_of_lt hk)
                have hstep : (G.induce (S' : Set (Ring5V L))ᶜ).Adj
                    ⟨f ⟨k, by omega⟩, hr _ (hlay _)⟩ ⟨f ⟨k + 1, hk⟩, hr _ (hlay _)⟩ :=
                  hnext ▸ hadj ⟨k, by omega⟩
                exact (ih (by omega)).trans hstep.reachable
            exact (hfrom0 i.1 i.2).symm.trans (hfrom0 j.1 j.2)
          fin_cases r
          · rcases v₁ with i | _ | _ | _ | _ <;> rcases v₂ with i' | _ | _ | _ | _ <;>
              try (exfalso; simp at hv₁lay hv₂lay; done)
            exact hcyc2 L (by omega) Ring5V.l0 (fun _ ↦ rfl) (fun _ ↦ Or.inl rfl) i i'
          · rcases v₁ with _ | j | _ | _ | _ <;> rcases v₂ with _ | j' | _ | _ | _ <;>
              try (exfalso; simp at hv₁lay hv₂lay; done)
            exact hcyc2 (2 * L) (by omega) Ring5V.l1 (fun _ ↦ rfl) (fun _ ↦ Or.inl rfl) j j'
          · rcases v₁ with _ | _ | j | _ | _ <;> rcases v₂ with _ | _ | j' | _ | _ <;>
              try (exfalso; simp at hv₁lay hv₂lay; done)
            exact hcyc2 (2 * L) (by omega) Ring5V.l2 (fun _ ↦ rfl) (fun _ ↦ Or.inl rfl) j j'
          · rcases v₁ with _ | _ | _ | j | _ <;> rcases v₂ with _ | _ | _ | j' | _ <;>
              try (exfalso; simp at hv₁lay hv₂lay; done)
            exact hcyc2 (2 * L) (by omega) Ring5V.l3 (fun _ ↦ rfl) (fun _ ↦ Or.inl rfl) j j'
          · rcases v₁ with _ | _ | _ | _ | i <;> rcases v₂ with _ | _ | _ | _ | i' <;>
              try (exfalso; simp at hv₁lay hv₂lay; done)
            exact hcyc2 L (by omega) Ring5V.l4 (fun _ ↦ rfl) (fun _ ↦ Or.inl rfl) i i'
        obtain ⟨p⟩ := hreach
        have hwalk : ∀ {a b : ((S' : Set (Ring5V L))ᶜ : Set (Ring5V L))}
            (q : (G.induce (S' : Set (Ring5V L))ᶜ).Walk a b), a.1 ∈ K → b.1 ∈ K := by
          intro a b q
          induction q with
          | nil => exact id
          | @cons x y z hxy _ ih =>
            intro hxK
            exact ih ((hKclosed x.1 hxK y.1 hxy).resolve_right y.2)
        exact hwalk p hv₁K
      -- Case-split on `t_star ∈ {0, 1, 2, 3}` (cannot be 4 since `t_star < r_int ≤ 4`).
      generalize ht_def : t_star = ts at hv_star_lay ht_lt hno_above hnb_in_S'
      fin_cases ts
      · -- Case `t_star = 0`: `K₀ = {i | l0 i ∈ K}` has `≥ 2*m + 1` neighbors in `S' ∩ l1`
        let A : Finset (Fin L) := Finset.univ.filter fun i ↦ Ring5V.l0 i ∈ K
        have hAne : A.Nonempty := by
          obtain ⟨i, rfl⟩ : ∃ i, v_star = .l0 i := by
            cases v_star <;> simp at hv_star_lay ⊢
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_star_K⟩⟩
        let S1 : Finset (Fin (2 * L)) := Finset.univ.filter fun j ↦ Ring5V.l1 j ∈ S'
        let S0 : Finset (Fin L) := Finset.univ.filter fun i ↦ Ring5V.l0 i ∈ S'
        have hS01 : S0.card + S1.card ≤ S'.card := by
          let f0 : Fin L → Ring5V L := Ring5V.l0
          let f1 : Fin (2 * L) → Ring5V L := Ring5V.l1
          have hsub : S0.image f0 ∪ S1.image f1 ⊆ S' := by
            intro x hx
            rcases Finset.mem_union.mp hx with h | h
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
              exact (Finset.mem_filter.mp hi).2
            · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
              exact (Finset.mem_filter.mp hj).2
          have hdisj : Disjoint (S0.image f0) (S1.image f1) := by
            rw [Finset.disjoint_left]
            rintro x hx0 hx1
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx0
            obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx1
            cases h
          rw [← Finset.card_image_of_injective S0 (fun _ _ h ↦ Ring5V.l0.inj h),
            ← Finset.card_image_of_injective S1 (fun _ _ h ↦ Ring5V.l1.inj h),
            ← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card hsub
        have h2m : 2 * A.card ≤ S1.card := by
          let E1 : Finset (Fin (2 * L)) := A.image even2 ∪ A.image odd2
          have hE1_sub : E1 ⊆ S1 := by
            intro j hj
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases Finset.mem_union.mp hj with h | h
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
              exact hnb_in_S' _ (Finset.mem_filter.mp hi).2 (.l1 (even2 i))
                (Or.inr (Or.inl rfl)) (by simp)
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
              exact hnb_in_S' _ (Finset.mem_filter.mp hi).2 (.l1 (odd2 i))
                (Or.inr (Or.inr rfl)) (by simp)
          have hdisj : Disjoint (A.image even2) (A.image odd2) := by
            rw [Finset.disjoint_left]
            rintro j hj1 hj2
            obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp hj1
            obtain ⟨i2, _, h⟩ := Finset.mem_image.mp hj2
            exact even2_ne_odd2 i1 i2 h.symm
          calc 2 * A.card = A.card + A.card := by omega
            _ = (A.image even2).card + (A.image odd2).card := by
                rw [Finset.card_image_of_injective _ even2_injective,
                  Finset.card_image_of_injective _ odd2_injective]
            _ = E1.card := (Finset.card_union_of_disjoint hdisj).symm
            _ ≤ S1.card := Finset.card_le_card hE1_sub
        have hA_le2 : A.card ≤ 2 := by omega
        -- Since `A.card ≤ 2` and `L ≥ 8`, `A` has `≥ 2` neighbors in `S0`, AND `≥ 2*A.card + 1` in
        -- `S1`!
        have hS0_ge2 : 2 ≤ S0.card := by
          refine (cycle_boundary_ge_two (by omega : 3 ≤ L) hAne (by omega)).trans ?_
          refine Finset.card_le_card fun y hy ↦ ?_
          obtain ⟨_, hyA, hnb⟩ := Finset.mem_filter.mp hy
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hnb with h | h
          · exact (hKclosed _ (Finset.mem_filter.mp h).2 (.l0 y)
              (Or.inr (finPrev_finNext _ _).symm)).resolve_left fun hK ↦
                hyA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩)
          · exact (hKclosed _ (Finset.mem_filter.mp h).2 (.l0 y)
              (Or.inl (finNext_finPrev _ _).symm)).resolve_left fun hK ↦
                hyA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩)
        -- Find `i ∈ A` with `finPrev i ∉ A`, giving extra neighbor `predOdd2 i ∈ S1 \ (even2 '' A ∪
        -- odd2 '' A)`
        have hex_prev : ∃ i ∈ A, finPrev (by omega) i ∉ A := by
          by_contra hall; push Not at hall
          obtain ⟨i₀, hi₀⟩ := hAne
          have hiter : ∀ k : ℕ, (finPrev (by omega))^[k] i₀ ∈ A := fun k ↦ by
            induction k with
            | zero => exact hi₀
            | succ k ih => rw [Function.iterate_succ_apply']; exact hall _ ih
          have hsub : Finset.univ ⊆ A := fun x _ ↦ by
            have hk : (finPrev (by omega))^[(i₀.1 + L - x.1) % L] i₀ = x := by
              have hval : ∀ m : ℕ, ((finPrev (by omega))^[m] i₀).1 = (i₀.1 + L - m % L) % L := by
                intro m; induction m with
                | zero => simp [Nat.mod_eq_of_lt i₀.2]
                | succ m ih =>
                  rw [Function.iterate_succ_apply']; simp only [finPrev_val]; rw [ih]
                  have hmlt : m % L < L := Nat.mod_lt m (by omega)
                  by_cases hm : m % L + 1 < L
                  · have hm1 : (m + 1) % L = m % L + 1 := by
                      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt hm]
                    rw [hm1, show (i₀.1 + L - m % L) % L + L - 1 =
                        (i₀.1 + L - m % L) % L + (L - 1) by omega,
                      Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                      show i₀.1 + L - m % L + (L - 1) = (i₀.1 + L - (m % L + 1)) + L by omega,
                      Nat.add_mod_right]
                  · have hm1 : (m + 1) % L = 0 := by
                      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L),
                        show m % L + 1 = L by omega, Nat.mod_self]
                    rw [hm1, Nat.sub_zero, show (i₀.1 + L - m % L) % L + L - 1 =
                        (i₀.1 + L - m % L) % L + (L - 1) by omega,
                      Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                      show i₀.1 + L - m % L + (L - 1) = i₀.1 + L by omega]
              apply Fin.ext; rw [hval, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
              by_cases hix : x.1 ≤ i₀.1
              · have h1 : (i₀.1 + L - x.1) % L = i₀.1 - x.1 := by
                  rw [show i₀.1 + L - x.1 = (i₀.1 - x.1) + L by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]
                rw [h1, show i₀.1 + L - (i₀.1 - x.1) = x.1 + L by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt x.2]
              · have h1 : (i₀.1 + L - x.1) % L = i₀.1 + L - x.1 := Nat.mod_eq_of_lt (by omega)
                rw [h1, show i₀.1 + L - (i₀.1 + L - x.1) = x.1 by omega, Nat.mod_eq_of_lt x.2]
            exact hk ▸ hiter _
          have := Finset.card_le_card hsub; rw [Finset.card_univ, Fintype.card_fin] at this; omega
        obtain ⟨i_ex, hi_exA, hi_ex_prev⟩ := hex_prev
        let E1 : Finset (Fin (2 * L)) := A.image even2 ∪ A.image odd2
        have hpo_not : predOdd2 (by omega) i_ex ∉ E1 := by
          rw [predOdd2_eq_odd2_finPrev]
          intro hmem
          rcases Finset.mem_union.mp hmem with h | h
          · obtain ⟨i', _, heq⟩ := Finset.mem_image.mp h
            exact even2_ne_odd2 _ _ heq
          · obtain ⟨i', hi', heq⟩ := Finset.mem_image.mp h
            exact hi_ex_prev ((odd2_injective heq) ▸ hi')
        have hpo_S1 : predOdd2 (by omega) i_ex ∈ S1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hnb_in_S' _ (Finset.mem_filter.mp hi_exA).2 (.l1 (predOdd2 (by omega) i_ex))
              (Or.inl rfl) (by simp)⟩
        have hE1_sub : insert (predOdd2 (by omega) i_ex) E1 ⊆ S1 := by
          refine Finset.insert_subset_iff.mpr ⟨hpo_S1, fun j hj ↦ ?_⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_union.mp hj with h | h
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
            exact hnb_in_S' _ (Finset.mem_filter.mp hi).2 (.l1 (even2 i))
              (Or.inr (Or.inl rfl)) (by simp)
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
            exact hnb_in_S' _ (Finset.mem_filter.mp hi).2 (.l1 (odd2 i))
              (Or.inr (Or.inr rfl)) (by simp)
        have hS1_ge3 : 2 * A.card + 1 ≤ S1.card := by
          have hdisj : Disjoint (A.image even2) (A.image odd2) := by
            rw [Finset.disjoint_left]; rintro _ h1 h2
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨b, _, h⟩ := Finset.mem_image.mp h2
            exact even2_ne_odd2 a b h.symm
          have hc := Finset.card_le_card hE1_sub
          rw [Finset.card_insert_of_notMem hpo_not, Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ even2_injective,
            Finset.card_image_of_injective _ odd2_injective] at hc
          omega
        have hAne_card : 1 ≤ A.card := Finset.card_pos.mpr hAne
        omega
      · -- Case `t_star = 1`: `K₁ ⊆ l1`, neighbors in `l2` are in `S'`, lower layer `l0`
        let A : Finset (Fin (2 * L)) := Finset.univ.filter fun j ↦ Ring5V.l1 j ∈ K
        have hAne : A.Nonempty := by
          obtain ⟨j, rfl⟩ : ∃ j, v_star = .l1 j := by
            cases v_star <;> simp at hv_star_lay ⊢
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_star_K⟩⟩
        let S1 : Finset (Fin (2 * L)) := Finset.univ.filter fun j ↦ Ring5V.l1 j ∈ S'
        let S2 : Finset (Fin (2 * L)) := Finset.univ.filter fun j ↦ Ring5V.l2 j ∈ S'
        let S0 : Finset (Fin L) := Finset.univ.filter fun i ↦ Ring5V.l0 i ∈ S'
        have hS012 : S0.card + S1.card + S2.card ≤ S'.card := by
          have hsub : S0.image Ring5V.l0 ∪ S1.image Ring5V.l1 ∪ S2.image Ring5V.l2 ⊆ S' := by
            intro x hx
            rcases Finset.mem_union.mp hx with h | h
            · rcases Finset.mem_union.mp h with h0 | h1
              · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h0; exact (Finset.mem_filter.mp hi).2
              · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h1; exact (Finset.mem_filter.mp hj).2
            · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h; exact (Finset.mem_filter.mp hj).2
          have hd01 : Disjoint (S0.image Ring5V.l0) (S1.image Ring5V.l1) := by
            rw [Finset.disjoint_left]; rintro _ h0 h1
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h0
            obtain ⟨_, _, h⟩ := Finset.mem_image.mp h1; cases h
          have hd012 : Disjoint (S0.image Ring5V.l0 ∪ S1.image Ring5V.l1) (S2.image Ring5V.l2) := by
            rw [Finset.disjoint_left]; rintro _ h01 h2
            obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
            rcases Finset.mem_union.mp h01 with h0 | h1
            · obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h0; rw [← h] at h'; cases h'
            · obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h1; rw [← h] at h'; cases h'
          rw [← Finset.card_image_of_injective S0 (fun _ _ h ↦ Ring5V.l0.inj h),
            ← Finset.card_image_of_injective S1 (fun _ _ h ↦ Ring5V.l1.inj h),
            ← Finset.card_image_of_injective S2 (fun _ _ h ↦ Ring5V.l2.inj h),
            ← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012]
          exact Finset.card_le_card hsub
        have hA_sub_S2 : A ⊆ S2 := fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hnb_in_S' _ (Finset.mem_filter.mp hj).2 (.l2 j) (Or.inl rfl) (by simp)⟩
        have hA_le4 : A.card ≤ 4 := (Finset.card_le_card hA_sub_S2).trans (by omega)
        -- Find `j ∈ A` with `finNext j ∉ A`, giving extra neighbor `finNext j ∈ S2 \ A`
        have hex_next : ∃ j ∈ A, finNext (by omega) j ∉ A := by
          by_contra hall; push Not at hall
          obtain ⟨j₀, hj₀⟩ := hAne
          have hiter : ∀ k : ℕ, (finNext (by omega))^[k] j₀ ∈ A := fun k ↦ by
            induction k with
            | zero => exact hj₀
            | succ k ih => rw [Function.iterate_succ_apply']; exact hall _ ih
          have hsub : Finset.univ ⊆ A := fun x _ ↦ by
            have hk : (finNext (by omega))^[(x.1 + 2 * L - j₀.1) % (2 * L)] j₀ = x := by
              have hval : ∀ m : ℕ, ((finNext (by omega))^[m] j₀).1 = (j₀.1 + m) % (2 * L) := by
                intro m; induction m with
                | zero => simp [Nat.mod_eq_of_lt j₀.2]
                | succ m ih =>
                  rw [Function.iterate_succ_apply']; simp only [finNext_val]; rw [ih]
                  rw [Nat.add_mod ((j₀.1 + m) % (2 * L)) 1, Nat.mod_mod, ← Nat.add_mod,
                    Nat.add_assoc]
              apply Fin.ext; rw [hval]
              rw [Nat.add_mod j₀.1 ((x.1 + 2 * L - j₀.1) % (2 * L)), Nat.mod_mod, ← Nat.add_mod,
                show j₀.1 + (x.1 + 2 * L - j₀.1) = x.1 + 2 * L by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt x.2]
            exact hk ▸ hiter _
          have := Finset.card_le_card hsub; rw [Finset.card_univ, Fintype.card_fin] at this; omega
        obtain ⟨j_ex, hj_exA, hj_ex_next⟩ := hex_next
        have hS2_ge : A.card + 1 ≤ S2.card := by
          have hsub : insert (finNext (by omega) j_ex) A ⊆ S2 :=
            Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hnb_in_S' _ (Finset.mem_filter.mp hj_exA).2 (.l2 (finNext (by omega) j_ex))
                (Or.inr rfl) (by simp)⟩, hA_sub_S2⟩
          have hc := Finset.card_le_card hsub
          rwa [Finset.card_insert_of_notMem hj_ex_next] at hc
        have hS1_ge2 : 2 ≤ S1.card := by
          refine (cycle_boundary_ge_two (by omega : 3 ≤ 2 * L) hAne (by omega)).trans ?_
          refine Finset.card_le_card fun y hy ↦ ?_
          obtain ⟨_, hyA, hnb⟩ := Finset.mem_filter.mp hy
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hnb with h | h
          · exact (hKclosed _ (Finset.mem_filter.mp h).2 (.l1 y)
              (Or.inr (finPrev_finNext _ _).symm)).resolve_left fun hK ↦
                hyA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩)
          · exact (hKclosed _ (Finset.mem_filter.mp h).2 (.l1 y)
              (Or.inl (finNext_finPrev _ _).symm)).resolve_left fun hK ↦
                hyA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩)
        have hAne_card : 1 ≤ A.card := Finset.card_pos.mpr hAne
        -- So `A.card = 1`, `S1.card = 2`, `S2.card = 2`, and `S0.card = 0`!
        have hS0_zero : S0.card = 0 := by omega
        have hl0_free : ∀ v : Ring5V L, v.layer = 0 → v ∉ S' := by
          intro v hv hvS'
          obtain ⟨i, rfl⟩ : ∃ i, v = .l0 i := by
            cases v <;> simp at hv ⊢
          have : i ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS'⟩
          exact (Finset.card_pos.mpr ⟨i, this⟩).ne' hS0_zero
        -- `j_ex ∈ A` has a neighbor `l0 i₀` in layer 0, which is not in `S'`, hence in `K`.
        have hex_l0 : ∃ i₀ : Fin L, Ring5V.l0 i₀ ∈ K := by
          rcases fin_two_mul_cases j_ex with ⟨i, hi⟩ | ⟨i, hi⟩
          · refine ⟨i, (hKclosed _ (Finset.mem_filter.mp hj_exA).2 (.l0 i)
              (Or.inr (Or.inl hi))).resolve_right (hl0_free (.l0 i) rfl)⟩
          · refine ⟨i, (hKclosed _ (Finset.mem_filter.mp hj_exA).2 (.l0 i)
              (Or.inr (Or.inr hi))).resolve_right (hl0_free (.l0 i) rfl)⟩
        obtain ⟨i₀, hi₀K⟩ := hex_l0
        have hall_l0 : ∀ i : Fin L, Ring5V.l0 i ∈ K := fun i ↦
          hfull_layer 0 hl0_free ⟨.l0 i₀, hi₀K, rfl⟩ (.l0 i) rfl
        -- Every vertex `l1 j ∉ S'` has a neighbor in `l0`, hence lies in `K`!
        have hA_big : 2 * L - S1.card ≤ A.card := by
          have hsub : Finset.univ \ S1 ⊆ A := fun j hj ↦ by
            have hjS' : Ring5V.l1 j ∉ S' := fun h ↦
              (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases fin_two_mul_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
            · exact (hKclosed _ (hall_l0 i) (.l1 (even2 i)) (Or.inr (Or.inl rfl))).resolve_right
                hjS'
            · exact (hKclosed _ (hall_l0 i) (.l1 (odd2 i)) (Or.inr (Or.inr rfl))).resolve_right
                hjS'
          have hc := Finset.card_le_card hsub
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at hc
          exact hc
        omega
      · -- Case `t_star = 2`: `K₂ ⊆ l2`, neighbors in `l3` are in `S'`, lower layer `l1`
        let A : Finset (Fin (2 * L)) := Finset.univ.filter fun j ↦ Ring5V.l2 j ∈ K
        have hAne : A.Nonempty := by
          obtain ⟨j, rfl⟩ : ∃ j, v_star = .l2 j := by
            cases v_star <;> simp at hv_star_lay ⊢
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_star_K⟩⟩
        let S2 : Finset (Fin (2 * L)) := Finset.univ.filter fun j ↦ Ring5V.l2 j ∈ S'
        let S3 : Finset (Fin (2 * L)) := Finset.univ.filter fun j ↦ Ring5V.l3 j ∈ S'
        let S1 : Finset (Fin (2 * L)) := Finset.univ.filter fun j ↦ Ring5V.l1 j ∈ S'
        have hS123 : S1.card + S2.card + S3.card ≤ S'.card := by
          have hsub : S1.image Ring5V.l1 ∪ S2.image Ring5V.l2 ∪ S3.image Ring5V.l3 ⊆ S' := by
            intro x hx
            rcases Finset.mem_union.mp hx with h | h
            · rcases Finset.mem_union.mp h with h1 | h2
              · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h1; exact (Finset.mem_filter.mp hj).2
              · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2; exact (Finset.mem_filter.mp hj).2
            · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h; exact (Finset.mem_filter.mp hj).2
          have hd12 : Disjoint (S1.image Ring5V.l1) (S2.image Ring5V.l2) := by
            rw [Finset.disjoint_left]; rintro _ h1 h2
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
          have hd123 : Disjoint (S1.image Ring5V.l1 ∪ S2.image Ring5V.l2) (S3.image Ring5V.l3) := by
            rw [Finset.disjoint_left]; rintro _ h12 h3
            obtain ⟨_, _, h⟩ := Finset.mem_image.mp h3
            rcases Finset.mem_union.mp h12 with h1 | h2
            · obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h1; rw [← h] at h'; cases h'
            · obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h2; rw [← h] at h'; cases h'
          rw [← Finset.card_image_of_injective S1 (fun _ _ h ↦ Ring5V.l1.inj h),
            ← Finset.card_image_of_injective S2 (fun _ _ h ↦ Ring5V.l2.inj h),
            ← Finset.card_image_of_injective S3 (fun _ _ h ↦ Ring5V.l3.inj h),
            ← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123]
          exact Finset.card_le_card hsub
        have hA_sub_S3 : A ⊆ S3 := fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hnb_in_S' _ (Finset.mem_filter.mp hj).2 (.l3 j) (Or.inl rfl) (by simp)⟩
        have hA_le4 : A.card ≤ 4 := (Finset.card_le_card hA_sub_S3).trans (by omega)
        -- Find `j ∈ A` with `finPrev j ∉ A`, giving extra neighbor `finPrev j ∈ S3 \ A`
        have hex_prev : ∃ j ∈ A, finPrev (by omega) j ∉ A := by
          by_contra hall; push Not at hall
          obtain ⟨j₀, hj₀⟩ := hAne
          have hiter : ∀ k : ℕ, (finPrev (by omega))^[k] j₀ ∈ A := fun k ↦ by
            induction k with
            | zero => exact hj₀
            | succ k ih => rw [Function.iterate_succ_apply']; exact hall _ ih
          have hsub : Finset.univ ⊆ A := fun x _ ↦ by
            have hk : (finPrev (by omega))^[(j₀.1 + 2 * L - x.1) % (2 * L)] j₀ = x := by
              have hval : ∀ m : ℕ, ((finPrev (by omega))^[m] j₀).1 =
                  (j₀.1 + 2 * L - m % (2 * L)) % (2 * L) := by
                intro m; induction m with
                | zero => simp [Nat.mod_eq_of_lt j₀.2]
                | succ m ih =>
                  rw [Function.iterate_succ_apply']; simp only [finPrev_val]; rw [ih]
                  have hmlt : m % (2 * L) < 2 * L := Nat.mod_lt m (by omega)
                  by_cases hm : m % (2 * L) + 1 < 2 * L
                  · have hm1 : (m + 1) % (2 * L) = m % (2 * L) + 1 := by
                      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * L),
                        Nat.mod_eq_of_lt hm]
                    rw [hm1, show (j₀.1 + 2 * L - m % (2 * L)) % (2 * L) + 2 * L - 1 =
                        (j₀.1 + 2 * L - m % (2 * L)) % (2 * L) + (2 * L - 1) by omega,
                      Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                      show j₀.1 + 2 * L - m % (2 * L) + (2 * L - 1) =
                        (j₀.1 + 2 * L - (m % (2 * L) + 1)) + 2 * L by omega,
                      Nat.add_mod_right]
                  · have hm1 : (m + 1) % (2 * L) = 0 := by
                      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * L),
                        show m % (2 * L) + 1 = 2 * L by omega, Nat.mod_self]
                    rw [hm1, Nat.sub_zero,
                      show (j₀.1 + 2 * L - m % (2 * L)) % (2 * L) + 2 * L - 1 =
                        (j₀.1 + 2 * L - m % (2 * L)) % (2 * L) + (2 * L - 1) by omega,
                      Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                      show j₀.1 + 2 * L - m % (2 * L) + (2 * L - 1) =
                        j₀.1 + 2 * L by omega]
              apply Fin.ext; rw [hval, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
              by_cases hjx : x.1 ≤ j₀.1
              · have h1 : (j₀.1 + 2 * L - x.1) % (2 * L) = j₀.1 - x.1 := by
                  rw [show j₀.1 + 2 * L - x.1 = (j₀.1 - x.1) + 2 * L by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [h1, show j₀.1 + 2 * L - (j₀.1 - x.1) = x.1 + 2 * L by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
              · have h1 : (j₀.1 + 2 * L - x.1) % (2 * L) = j₀.1 + 2 * L - x.1 :=
                  Nat.mod_eq_of_lt (by omega)
                rw [h1, show j₀.1 + 2 * L - (j₀.1 + 2 * L - x.1) = x.1 by omega,
                  Nat.mod_eq_of_lt x.2]
            exact hk ▸ hiter _
          have := Finset.card_le_card hsub; rw [Finset.card_univ, Fintype.card_fin] at this; omega
        obtain ⟨j_ex, hj_exA, hj_ex_prev⟩ := hex_prev
        have hS3_ge : A.card + 1 ≤ S3.card := by
          have hsub : insert (finPrev (by omega) j_ex) A ⊆ S3 :=
            Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hnb_in_S' _ (Finset.mem_filter.mp hj_exA).2 (.l3 (finPrev (by omega) j_ex))
                (Or.inr (finNext_finPrev _ _).symm) (by simp)⟩, hA_sub_S3⟩
          have hc := Finset.card_le_card hsub
          rwa [Finset.card_insert_of_notMem hj_ex_prev] at hc
        have hS2_ge2 : 2 ≤ S2.card := by
          refine (cycle_boundary_ge_two (by omega : 3 ≤ 2 * L) hAne (by omega)).trans ?_
          refine Finset.card_le_card fun y hy ↦ ?_
          obtain ⟨_, hyA, hnb⟩ := Finset.mem_filter.mp hy
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hnb with h | h
          · exact (hKclosed _ (Finset.mem_filter.mp h).2 (.l2 y)
              (Or.inr (finPrev_finNext _ _).symm)).resolve_left fun hK ↦
                hyA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩)
          · exact (hKclosed _ (Finset.mem_filter.mp h).2 (.l2 y)
              (Or.inl (finNext_finPrev _ _).symm)).resolve_left fun hK ↦
                hyA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩)
        have hAne_card : 1 ≤ A.card := Finset.card_pos.mpr hAne
        have hS1_zero : S1.card = 0 := by omega
        have hl1_free : ∀ v : Ring5V L, v.layer = 1 → v ∉ S' := by
          intro v hv hvS'
          obtain ⟨j, rfl⟩ : ∃ j, v = .l1 j := by
            cases v <;> simp at hv ⊢
          exact (Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS'⟩⟩).ne'
            hS1_zero
        have hl1_mem : Ring5V.l1 j_ex ∈ K :=
          (hKclosed _ (Finset.mem_filter.mp hj_exA).2 (.l1 j_ex) (Or.inl rfl)).resolve_right
            (hl1_free (.l1 j_ex) rfl)
        have hall_l1 : ∀ j : Fin (2 * L), Ring5V.l1 j ∈ K := fun j ↦
          hfull_layer 1 hl1_free ⟨.l1 j_ex, hl1_mem, rfl⟩ (.l1 j) rfl
        have hA_big : 2 * L - S2.card ≤ A.card := by
          have hsub : Finset.univ \ S2 ⊆ A := fun j hj ↦ by
            have hjS' : Ring5V.l2 j ∉ S' := fun h ↦
              (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hKclosed _ (hall_l1 j) (.l2 j) (Or.inl rfl)).resolve_right hjS'⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at hc
          exact hc
        omega
      · -- Case `t_star = 3` (so `r_int = 4`): `K₃ ⊆ l3`, neighbors in `l4` are in `S'`
        let A : Finset (Fin (2 * L)) := Finset.univ.filter fun j ↦ Ring5V.l3 j ∈ K
        have hAne : A.Nonempty := by
          obtain ⟨j, rfl⟩ : ∃ j, v_star = .l3 j := by
            cases v_star <;> simp at hv_star_lay ⊢
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_star_K⟩⟩
        let S2 : Finset (Fin (2 * L)) := Finset.univ.filter fun j ↦ Ring5V.l2 j ∈ S'
        let S3 : Finset (Fin (2 * L)) := Finset.univ.filter fun j ↦ Ring5V.l3 j ∈ S'
        let S4 : Finset (Fin L) := Finset.univ.filter fun i ↦ Ring5V.l4 i ∈ S'
        have hS234 : S2.card + S3.card + S4.card ≤ S'.card := by
          have hsub : S2.image Ring5V.l2 ∪ S3.image Ring5V.l3 ∪ S4.image Ring5V.l4 ⊆ S' := by
            intro x hx
            rcases Finset.mem_union.mp hx with h | h
            · rcases Finset.mem_union.mp h with h2 | h3
              · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2; exact (Finset.mem_filter.mp hj).2
              · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h3; exact (Finset.mem_filter.mp hj).2
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h; exact (Finset.mem_filter.mp hi).2
          have hd23 : Disjoint (S2.image Ring5V.l2) (S3.image Ring5V.l3) := by
            rw [Finset.disjoint_left]; rintro _ h2 h3
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
            obtain ⟨_, _, h⟩ := Finset.mem_image.mp h3; cases h
          have hd234 : Disjoint (S2.image Ring5V.l2 ∪ S3.image Ring5V.l3) (S4.image Ring5V.l4) := by
            rw [Finset.disjoint_left]; rintro _ h23 h4
            obtain ⟨_, _, h⟩ := Finset.mem_image.mp h4
            rcases Finset.mem_union.mp h23 with h2 | h3
            · obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h2; rw [← h] at h'; cases h'
            · obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h3; rw [← h] at h'; cases h'
          rw [← Finset.card_image_of_injective S2 (fun _ _ h ↦ Ring5V.l2.inj h),
            ← Finset.card_image_of_injective S3 (fun _ _ h ↦ Ring5V.l3.inj h),
            ← Finset.card_image_of_injective S4 (fun _ _ h ↦ Ring5V.l4.inj h),
            ← Finset.card_union_of_disjoint hd23, ← Finset.card_union_of_disjoint hd234]
          exact Finset.card_le_card hsub
        -- Map each `j ∈ A` to its `l4`-neighbor(s) in `S4`
        have htoS4_half : ∀ j ∈ A, (⟨j.1 / 2, by omega⟩ : Fin L) ∈ S4 := fun j hj ↦ by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases fin_two_mul_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · have hd : (⟨(even2 i).1 / 2, by omega⟩ : Fin L) = i := by
              apply Fin.ext; simp only [even2_val]; omega
            rw [hd]
            exact hnb_in_S' _ (Finset.mem_filter.mp hj).2 (.l4 i) (Or.inr (Or.inl rfl))
              (by simp)
          · have hd : (⟨(odd2 i).1 / 2, by omega⟩ : Fin L) = i := by
              apply Fin.ext; simp only [odd2_val]; omega
            rw [hd]
            exact hnb_in_S' _ (Finset.mem_filter.mp hj).2 (.l4 i) (Or.inr (Or.inr rfl))
              (by simp)
        have htoS4_odd_next : ∀ i : Fin L, odd2 i ∈ A → finNext (by omega) i ∈ S4 := fun i hi ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hnb_in_S' _ (Finset.mem_filter.mp hi).2 (.l4 (finNext (by omega) i))
              (Or.inl (by rw [predOdd2_eq_odd2_finPrev, finPrev_finNext])) (by simp)⟩
        -- Bound `A.card ≤ 2 * S4.card` (since `j ↦ j / 2` is 2-to-1)
        have hA_le_2S4 : A.card ≤ 2 * S4.card := by
          let E : Finset (Fin (2 * L)) := S4.image even2 ∪ S4.image odd2
          have hsub : A ⊆ E := fun j hj ↦ by
            have hhalf := htoS4_half j hj
            rcases fin_two_mul_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
            · have hd : (⟨(even2 i).1 / 2, by omega⟩ : Fin L) = i := by
                apply Fin.ext; simp only [even2_val]; omega
              rw [hd] at hhalf
              exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hhalf)
            · have hd : (⟨(odd2 i).1 / 2, by omega⟩ : Fin L) = i := by
                apply Fin.ext; simp only [odd2_val]; omega
              rw [hd] at hhalf
              exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hhalf)
          calc A.card ≤ E.card := Finset.card_le_card hsub
            _ ≤ (S4.image even2).card + (S4.image odd2).card := Finset.card_union_le _ _
            _ ≤ S4.card + S4.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
            _ = 2 * S4.card := by omega
        -- Even tighter: if `S4.card ≤ 2`, then `A.card ≤ 3`!
        have hA_le3_of_S4_le2 : S4.card ≤ 2 → A.card ≤ 3 := by
          intro hS4_2
          -- Any `odd2 i ∈ A` requires BOTH `i ∈ S4` and `finNext i ∈ S4`!
          let O := Finset.univ.filter fun i : Fin L ↦ odd2 i ∈ A
          let Ev := Finset.univ.filter fun i : Fin L ↦ even2 i ∈ A
          have hEv_sub : Ev ⊆ S4 := fun i hi ↦ by
            have h := htoS4_half (even2 i) (Finset.mem_filter.mp hi).2
            have hd : (⟨(even2 i).1 / 2, by omega⟩ : Fin L) = i := by
              apply Fin.ext; simp only [even2_val]; omega
            rwa [hd] at h
          have hO_sub1 : O ⊆ S4 := fun i hi ↦ by
            have h := htoS4_half (odd2 i) (Finset.mem_filter.mp hi).2
            have hd : (⟨(odd2 i).1 / 2, by omega⟩ : Fin L) = i := by
              apply Fin.ext; simp only [odd2_val]; omega
            rwa [hd] at h
          have hO_sub2 : O.image (finNext (by omega)) ⊆ S4 := fun x hx ↦ by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
            exact htoS4_odd_next i (Finset.mem_filter.mp hi).2
          have hO_le1 : O.card ≤ 1 := by
            by_contra hge2; push Not at hge2
            obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hge2
            -- `i₁, i₂ ∈ S4` and `finNext i₁, finNext i₂ ∈ S4`, with `S4.card ≤ 2`
            -- forces `{finNext i₁, finNext i₂} = {i₁, i₂}`, so `finNext i₁ = i₂` and `finNext i₂ =
            -- i₁`
            have hsub12 : ({i₁, i₂} : Finset (Fin L)) ⊆ S4 :=
              Finset.insert_subset_iff.mpr ⟨hO_sub1 hi₁,
                Finset.singleton_subset_iff.mpr (hO_sub1 hi₂)⟩
            have hS4_eq : S4 = {i₁, i₂} :=
              (Finset.eq_of_subset_of_card_le hsub12
                (by rw [Finset.card_pair hne]; exact hS4_2)).symm
            have hf1 : finNext (by omega) i₁ ∈ ({i₁, i₂} : Finset (Fin L)) :=
              hS4_eq ▸ hO_sub2 (Finset.mem_image_of_mem _ hi₁)
            have hf2 : finNext (by omega) i₂ ∈ ({i₁, i₂} : Finset (Fin L)) :=
              hS4_eq ▸ hO_sub2 (Finset.mem_image_of_mem _ hi₂)
            have hn1 : finNext (by omega) i₁ = i₂ := by
              rcases Finset.mem_insert.mp hf1 with h | h
              · exact (finNext_ne_self (by omega) i₁ h).elim
              · exact Finset.mem_singleton.mp h
            have hn2 : finNext (by omega) i₂ = i₁ := by
              rcases Finset.mem_insert.mp hf2 with h | h
              · exact h
              · exact (finNext_ne_self (by omega) i₂ (Finset.mem_singleton.mp h)).elim
            exact finNext_ne_finPrev hL3 i₂ (hn2.trans ((finNext_eq_iff_eq_finPrev _).mp hn1))
          have hA_eq : A.card = Ev.card + O.card := by
            have hsub : A = Ev.image even2 ∪ O.image odd2 := by
              ext j; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and, Ev, O]
              constructor
              · intro hj
                rcases fin_two_mul_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
                · exact Or.inl ⟨i, hj, rfl⟩
                · exact Or.inr ⟨i, hj, rfl⟩
              · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> exact hi
            have hdisj : Disjoint (Ev.image even2) (O.image odd2) := by
              rw [Finset.disjoint_left]; rintro _ h1 h2
              obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨b, _, h⟩ := Finset.mem_image.mp h2
              exact even2_ne_odd2 a b h.symm
            rw [hsub, Finset.card_union_of_disjoint hdisj,
              Finset.card_image_of_injective _ even2_injective,
              Finset.card_image_of_injective _ odd2_injective]
          have hEv_le : Ev.card ≤ S4.card := Finset.card_le_card hEv_sub
          omega
        -- Since `S4.card ≤ 4` and `2*L ≥ 16`, `A.card ≤ 8 ≤ 2*L - 2`, so `2 ≤ S3.card`!
        have hS3_ge2 : 2 ≤ S3.card := by
          refine (cycle_boundary_ge_two (by omega : 3 ≤ 2 * L) hAne (by omega)).trans ?_
          refine Finset.card_le_card fun y hy ↦ ?_
          obtain ⟨_, hyA, hnb⟩ := Finset.mem_filter.mp hy
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hnb with h | h
          · exact (hKclosed _ (Finset.mem_filter.mp h).2 (.l3 y)
              (Or.inr (finPrev_finNext _ _).symm)).resolve_left fun hK ↦
                hyA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩)
          · exact (hKclosed _ (Finset.mem_filter.mp h).2 (.l3 y)
              (Or.inl (finNext_finPrev _ _).symm)).resolve_left fun hK ↦
                hyA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩)
        have hS4_pos : 1 ≤ S4.card := by
          obtain ⟨j₀, hj₀⟩ := hAne
          exact Finset.card_pos.mpr ⟨⟨j₀.1 / 2, by omega⟩, htoS4_half j₀ hj₀⟩
        -- Thus `S4.card ≤ 2` (so `A.card ≤ 3`) AND `S2.card ≤ 1`!
        have hS4_le2 : S4.card ≤ 2 := by omega
        have hA_le3 : A.card ≤ 3 := hA_le3_of_S4_le2 hS4_le2
        have hS2_le1 : S2.card ≤ 1 := by omega
        -- Since `S2.card ≤ 1`, deleting `S2` from the `2L`-cycle `l2` leaves `l2 \ S'` connected!
        obtain ⟨j₀, hj₀⟩ := hAne
        -- `l3 j₀` has TWO distinct neighbors `l2 j₀` and `l2 (finNext j₀)` in `l2`; since `S2.card
        -- ≤ 1`,
        -- at least one of them is outside `S'`, hence in `K`!
        have hex_l2 : ∃ k₀ : Fin (2 * L), Ring5V.l2 k₀ ∈ K := by
          by_cases h1 : Ring5V.l2 j₀ ∈ S'
          · have h2 : Ring5V.l2 (finNext (by omega) j₀) ∉ S' := by
              intro h2
              have hpair : ({j₀, finNext (by omega) j₀} : Finset (Fin (2 * L))) ⊆ S2 :=
                Finset.insert_subset_iff.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
                   Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)⟩
              have hc := Finset.card_le_card hpair
              rw [Finset.card_pair (finNext_ne_self (by omega) j₀).symm] at hc; omega
            exact ⟨finNext (by omega) j₀,
              (hKclosed _ (Finset.mem_filter.mp hj₀).2 (.l2 (finNext (by omega) j₀))
                (Or.inr rfl)).resolve_right h2⟩
          · exact ⟨j₀, (hKclosed _ (Finset.mem_filter.mp hj₀).2 (.l2 j₀)
              (Or.inl rfl)).resolve_right h1⟩
        obtain ⟨k₀, hk₀K⟩ := hex_l2
        -- Since `S2.card ≤ 1`, EVERY `k ∉ S2` is reachable from `k₀` in `l2 \ S2`, hence `l2 k ∈
        -- K`!
        have hall_l2 : ∀ k : Fin (2 * L), k ∉ S2 → Ring5V.l2 k ∈ K := by
          intro k hk
          have hk₀_not : k₀ ∉ S2 := fun h ↦
            hKS' (.l2 k₀) hk₀K (Finset.mem_filter.mp h).2
          -- Walk forward or backward around `Fin (2 * L)` avoiding the at-most-one vertex in `S2`.
          have hstep_fwd : ∀ m : ℕ, (∀ t ≤ m, (finNext (by omega))^[t] k₀ ∉ S2) →
              Ring5V.l2 ((finNext (by omega))^[m] k₀) ∈ K := by
            intro m; induction m with
            | zero => intro _; exact hk₀K
            | succ m ih =>
              intro hfree
              have hprev := ih (fun t ht ↦ hfree t (by omega))
              rw [Function.iterate_succ_apply']
              exact (hKclosed _ hprev (.l2 _) (Or.inl rfl)).resolve_right fun hS' ↦ by
                have hf := hfree (m + 1) le_rfl
                rw [Function.iterate_succ_apply'] at hf
                exact hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)
          have hstep_bwd : ∀ m : ℕ, (∀ t ≤ m, (finPrev (by omega))^[t] k₀ ∉ S2) →
              Ring5V.l2 ((finPrev (by omega))^[m] k₀) ∈ K := by
            intro m; induction m with
            | zero => intro _; exact hk₀K
            | succ m ih =>
              intro hfree
              have hprev := ih (fun t ht ↦ hfree t (by omega))
              rw [Function.iterate_succ_apply']
              exact (hKclosed _ hprev (.l2 _) (Or.inr rfl)).resolve_right fun hS' ↦ by
                have hf := hfree (m + 1) le_rfl
                rw [Function.iterate_succ_apply'] at hf
                exact hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)
          let d_fwd := (k.1 + 2 * L - k₀.1) % (2 * L)
          let d_bwd := (k₀.1 + 2 * L - k.1) % (2 * L)
          have hfwd_val : ∀ m : ℕ, ((finNext (by omega))^[m] k₀).1 = (k₀.1 + m) % (2 * L) := by
            intro m; induction m with
            | zero => simp [Nat.mod_eq_of_lt k₀.2]
            | succ m ih =>
              rw [Function.iterate_succ_apply']; simp only [finNext_val]; rw [ih]
              rw [Nat.add_mod ((k₀.1 + m) % (2 * L)) 1, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          have hbwd_val : ∀ m : ℕ, ((finPrev (by omega))^[m] k₀).1 =
              (k₀.1 + 2 * L - m % (2 * L)) % (2 * L) := by
            intro m; induction m with
            | zero => simp [Nat.mod_eq_of_lt k₀.2]
            | succ m ih =>
              rw [Function.iterate_succ_apply']; simp only [finPrev_val]; rw [ih]
              have hmlt : m % (2 * L) < 2 * L := Nat.mod_lt m (by omega)
              by_cases hm : m % (2 * L) + 1 < 2 * L
              · have hm1 : (m + 1) % (2 * L) = m % (2 * L) + 1 := by
                  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * L), Nat.mod_eq_of_lt hm]
                rw [hm1, show (k₀.1 + 2 * L - m % (2 * L)) % (2 * L) + 2 * L - 1 =
                    (k₀.1 + 2 * L - m % (2 * L)) % (2 * L) + (2 * L - 1) by omega,
                  Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show k₀.1 + 2 * L - m % (2 * L) + (2 * L - 1) =
                    (k₀.1 + 2 * L - (m % (2 * L) + 1)) + 2 * L by omega, Nat.add_mod_right]
              · have hm1 : (m + 1) % (2 * L) = 0 := by
                  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * L),
                    show m % (2 * L) + 1 = 2 * L by omega, Nat.mod_self]
                rw [hm1, Nat.sub_zero,
                  show (k₀.1 + 2 * L - m % (2 * L)) % (2 * L) + 2 * L - 1 =
                    (k₀.1 + 2 * L - m % (2 * L)) % (2 * L) + (2 * L - 1) by omega,
                  Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show k₀.1 + 2 * L - m % (2 * L) + (2 * L - 1) = k₀.1 + 2 * L by omega]
          have hfwd_hit : (finNext (by omega))^[d_fwd] k₀ = k := by
            apply Fin.ext; rw [hfwd_val]
            rw [Nat.add_mod k₀.1 d_fwd, Nat.mod_mod, ← Nat.add_mod,
              show k₀.1 + (k.1 + 2 * L - k₀.1) = k.1 + 2 * L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt k.2]
          have hbwd_hit : (finPrev (by omega))^[d_bwd] k₀ = k := by
            apply Fin.ext; rw [hbwd_val, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
            by_cases hk_le : k.1 ≤ k₀.1
            · have h1 : (k₀.1 + 2 * L - k.1) % (2 * L) = k₀.1 - k.1 := by
                rw [show k₀.1 + 2 * L - k.1 = (k₀.1 - k.1) + 2 * L by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              rw [h1, show k₀.1 + 2 * L - (k₀.1 - k.1) = k.1 + 2 * L by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt k.2]
            · have h1 : (k₀.1 + 2 * L - k.1) % (2 * L) = k₀.1 + 2 * L - k.1 :=
                Nat.mod_eq_of_lt (by omega)
              rw [h1, show k₀.1 + 2 * L - (k₀.1 + 2 * L - k.1) = k.1 by omega,
                Nat.mod_eq_of_lt k.2]
          by_cases hfp : ∀ t ≤ d_fwd, (finNext (by omega))^[t] k₀ ∉ S2
          · exact hfwd_hit ▸ hstep_fwd d_fwd hfp
          · push Not at hfp
            obtain ⟨t₁, ht₁_le, ht₁_S2⟩ := hfp
            refine hbwd_hit ▸ hstep_bwd d_bwd fun t₂ ht₂_le ht₂_S2 ↦ ?_
            have heq_s : (finNext (by omega))^[t₁] k₀ = (finPrev (by omega))^[t₂] k₀ :=
              Finset.card_le_one.mp hS2_le1 _ ht₁_S2 _ ht₂_S2
            have ht₁_pos : 0 < t₁ := by
              by_contra h0; have h0' : t₁ = 0 := by omega
              rw [h0'] at ht₁_S2; exact hk₀_not ht₁_S2
            have ht₂_pos : 0 < t₂ := by
              by_contra h0; have h0' : t₂ = 0 := by omega
              rw [h0'] at ht₂_S2; exact hk₀_not ht₂_S2
            have ht₁_lt : t₁ < d_fwd := lt_of_le_of_ne ht₁_le fun h ↦ by
              rw [h, hfwd_hit] at ht₁_S2; exact hk ht₁_S2
            have ht₂_lt : t₂ < d_bwd := lt_of_le_of_ne ht₂_le fun h ↦ by
              rw [h, hbwd_hit] at ht₂_S2; exact hk ht₂_S2
            have hsum_d : d_fwd + d_bwd = 2 * L := by
              have hne_kk0 : k ≠ k₀ := fun h ↦ by
                subst h; simp [d_fwd] at ht₁_lt
              have hval_ne : k.1 ≠ k₀.1 := fun h ↦ hne_kk0 (Fin.ext h)
              by_cases hlt : k₀.1 < k.1
              · have hf : d_fwd = k.1 - k₀.1 := by
                  dsimp only [d_fwd]
                  rw [show k.1 + 2 * L - k₀.1 = (k.1 - k₀.1) + 2 * L by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]
                have hb : d_bwd = k₀.1 + 2 * L - k.1 := Nat.mod_eq_of_lt (by omega)
                omega
              · have hf : d_fwd = k.1 + 2 * L - k₀.1 := Nat.mod_eq_of_lt (by omega)
                have hb : d_bwd = k₀.1 - k.1 := by
                  dsimp only [d_bwd]
                  rw [show k₀.1 + 2 * L - k.1 = (k₀.1 - k.1) + 2 * L by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]
                omega
            have hveq := congrArg Fin.val heq_s
            rw [hfwd_val, hbwd_val, Nat.mod_eq_of_lt (by omega : t₂ < 2 * L)] at hveq
            have hmod_zero : (t₁ + t₂) % (2 * L) = 0 := by
              have h1 : (k₀.1 + t₁ + t₂) % (2 * L) = k₀.1 % (2 * L) := by
                rw [Nat.add_mod (k₀.1 + t₁) t₂, hveq, ← Nat.add_mod,
                  show k₀.1 + 2 * L - t₂ + t₂ = k₀.1 + 2 * L by omega, Nat.add_mod_right]
              have h2 : (k₀.1 + (t₁ + t₂)) % (2 * L) = k₀.1 % (2 * L) := by
                rwa [← Nat.add_assoc]
              have hsub := Nat.modEq_iff_dvd' (show k₀.1 ≤ k₀.1 + (t₁ + t₂) by omega) |>.mp h2.symm
              rw [Nat.add_sub_cancel_left] at hsub
              exact Nat.mod_eq_zero_of_dvd hsub
            rw [Nat.mod_eq_of_lt (by omega : t₁ + t₂ < 2 * L)] at hmod_zero
            omega
        -- Now every `j ∈ Fin (2*L)` with `j ∉ S3` and `j ∉ S2` lies in `A`!
        have hA_big : 2 * L - S2.card - S3.card ≤ A.card := by
          have hsub : (Finset.univ \ S2) \ S3 ⊆ A := fun j hj ↦ by
            have hj2 : j ∉ S2 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).2
            have hj3 : j ∉ S3 := (Finset.mem_sdiff.mp hj).2
            have hjS' : Ring5V.l3 j ∉ S' := fun h ↦
              hj3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hKclosed _ (hall_l2 j hj2) (.l3 j) (Or.inl rfl)).resolve_right hjS'⟩
          have hc := Finset.card_le_card hsub
          have h1 : (Finset.univ \ S2).card = 2 * L - S2.card := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          have h2 : ((Finset.univ \ S2) \ S3).card ≥ (Finset.univ \ S2).card - S3.card := by
            have := Finset.card_sdiff_add_card_inter (Finset.univ \ S2) S3
            have hle : ((Finset.univ \ S2) ∩ S3).card ≤ S3.card :=
              Finset.card_le_card Finset.inter_subset_right
            omega
          omega
        omega
      · exact absurd ht_lt (not_lt.mpr (Fin.le_last r_int))
    -- Apply `hcore` (directly for layers `< r₀`, and via `ring5FlipIso` for layers `> r₀`)
    -- to show EVERY vertex `v ∉ S` reaches some vertex in layer `r₀` in `G.induce Sᶜ`!
    have hreach_r0 : ∀ (v : (Sᶜ : Set (Ring5V L))),
        ∃ w : (Sᶜ : Set (Ring5V L)), w.1.layer = r₀ ∧ (G.induce Sᶜ).Reachable v w := by
      intro v
      by_contra hno
      push Not at hno
      let K : Finset (Ring5V L) := Finset.univ.filter fun u ↦
        ∃ hu : u ∉ S, (G.induce Sᶜ).Reachable v ⟨u, hu⟩
      have hKne : K.Nonempty := ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2, .rfl⟩⟩
      have hKSf : ∀ u ∈ K, u ∉ Sf := fun u hu hSf ↦ by
        obtain ⟨huS, _⟩ := (Finset.mem_filter.mp hu).2
        exact huS ((hSf_mem u).mp hSf)
      have hKclosed : ∀ u ∈ K, ∀ w : Ring5V L, G.Adj u w → w ∈ K ∨ w ∈ Sf := by
        intro u hu w hadj
        by_cases hwS : w ∈ S
        · exact Or.inr ((hSf_mem w).mpr hwS)
        · left
          obtain ⟨huS, hru⟩ := (Finset.mem_filter.mp hu).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS, hru.trans ?_⟩
          exact Adj.reachable hadj
      have hK_ne_r0 : ∀ u ∈ K, u.layer ≠ r₀ := fun u hu hlay ↦ by
        obtain ⟨huS, hru⟩ := (Finset.mem_filter.mp hu).2
        exact hno ⟨u, huS⟩ hlay hru
      -- Since `K` is connected and avoids `r₀`, either all of `K` has `layer < r₀` or all has
      -- `layer > r₀`!
      have hadj_layer : ∀ u w : Ring5V L, G.Adj u w →
          u.layer.1 ≤ w.layer.1 + 1 ∧ w.layer.1 ≤ u.layer.1 + 1 := by
        intro u w h
        exact ring5Graph_adj_layer_diff h
      have hside : (∀ u ∈ K, u.layer < r₀) ∨ (∀ u ∈ K, r₀ < u.layer) := by
        by_cases hv_lt : v.1.layer < r₀
        · left; intro u hu
          obtain ⟨huS, ⟨p⟩⟩ := (Finset.mem_filter.mp hu).2
          have hwalk : ∀ {a b : (Sᶜ : Set (Ring5V L))} (q : (G.induce Sᶜ).Walk a b),
              (∀ x ∈ q.support, x.1.layer ≠ r₀) → a.1.layer < r₀ → b.1.layer < r₀ := by
            intro a b q
            induction q with
            | nil => intro _ h; exact h
            | @cons x y z hxy rest ih =>
              intro hne hx_lt
              have hxy_lay := hadj_layer x.1 y.1 hxy
              have hy_ne : y.1.layer ≠ r₀ := hne y (by simp)
              have hy_lt : y.1.layer < r₀ := by
                change y.1.layer.1 < r₀.1
                change x.1.layer.1 < r₀.1 at hx_lt
                have hne_val : y.1.layer.1 ≠ r₀.1 := fun h ↦ hy_ne (Fin.ext h)
                omega
              exact ih (fun w hw ↦ hne w (by simp [hw])) hy_lt
          exact hwalk p (fun x hx ↦ hK_ne_r0 x.1 (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, x.2, ⟨p.takeUntil x hx⟩⟩)) hv_lt
        · right
          have hv_gt : r₀ < v.1.layer := lt_of_le_of_ne (not_lt.mp hv_lt)
            (hK_ne_r0 v.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2, .rfl⟩)).symm
          intro u hu
          obtain ⟨huS, ⟨p⟩⟩ := (Finset.mem_filter.mp hu).2
          have hwalk : ∀ {a b : (Sᶜ : Set (Ring5V L))} (q : (G.induce Sᶜ).Walk a b),
              (∀ x ∈ q.support, x.1.layer ≠ r₀) → r₀ < a.1.layer → r₀ < b.1.layer := by
            intro a b q
            induction q with
            | nil => intro _ h; exact h
            | @cons x y z hxy rest ih =>
              intro hne hx_gt
              have hxy_lay := hadj_layer x.1 y.1 hxy
              have hy_ne : y.1.layer ≠ r₀ := hne y (by simp)
              have hy_gt : r₀ < y.1.layer := by
                change r₀.1 < y.1.layer.1
                change r₀.1 < x.1.layer.1 at hx_gt
                have hne_val : y.1.layer.1 ≠ r₀.1 := fun h ↦ hy_ne (Fin.ext h)
                omega
              exact ih (fun w hw ↦ hne w (by simp [hw])) hy_gt
          exact hwalk p (fun x hx ↦ hK_ne_r0 x.1 (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, x.2, ⟨p.takeUntil x hx⟩⟩)) hv_gt
      rcases hside with hlt | hgt
      · exact hcore r₀ Sf hSf_card (fun u hu hSf ↦ hr₀ u hu ((hSf_mem u).mp hSf))
          K hKne hKSf hKclosed hlt
      · -- Flip layers `0 ↔ 4, 1 ↔ 3` using `ring5FlipIso`!
        let r₀' : Fin 5 := ⟨4 - r₀.1, by omega⟩
        have hflip_lay : ∀ u : Ring5V L, u.flip.layer = ⟨4 - u.layer.1, by omega⟩ := by
          intro u; cases u <;> rfl
        let Sf' : Finset (Ring5V L) := Sf.image Ring5V.flip
        let K' : Finset (Ring5V L) := K.image Ring5V.flip
        have hflip_inj : Function.Injective (@Ring5V.flip L) :=
          Function.LeftInverse.injective Ring5V.flip_flip
        refine hcore r₀' Sf' (Finset.card_image_le.trans hSf_card) ?_ K' (hKne.image _) ?_ ?_ ?_
        · intro u hu huSf'
          obtain ⟨w, hwSf, rfl⟩ := Finset.mem_image.mp huSf'
          rw [hflip_lay] at hu
          have hw_lay : w.layer = r₀ := Fin.ext (by
            have := congrArg Fin.val hu; dsimp [r₀'] at this; omega)
          exact hr₀ w hw_lay ((hSf_mem w).mp hwSf)
        · intro u hu huSf'
          obtain ⟨w₁, hw₁K, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨w₂, hw₂Sf, heq⟩ := Finset.mem_image.mp huSf'
          exact hKSf w₁ hw₁K (hflip_inj heq.symm ▸ hw₂Sf)
        · intro u hu w hadj
          obtain ⟨u₀, hu₀K, rfl⟩ := Finset.mem_image.mp hu
          have hadj' : G.Adj u₀ w.flip := by
            have := (ring5FlipIso hL3).map_adj_iff.mpr hadj
            simpa using this
          rcases hKclosed u₀ hu₀K w.flip hadj' with hK' | hS'
          · exact Or.inl (Finset.mem_image.mpr ⟨w.flip, hK', w.flip_flip⟩)
          · exact Or.inr (Finset.mem_image.mpr ⟨w.flip, hS', w.flip_flip⟩)
        · intro u hu
          obtain ⟨w, hwK, rfl⟩ := Finset.mem_image.mp hu
          rw [hflip_lay]
          have hw_gt := hgt w hwK
          change 4 - w.layer.1 < 4 - r₀.1
          change r₀.1 < w.layer.1 at hw_gt
          omega
    -- Finally, any two `u, v ∈ Sᶜ` both reach layer `r₀`, which is connected in `G.induce Sᶜ`!
    intro u v
    obtain ⟨wu, hwu_lay, hru⟩ := hreach_r0 u
    obtain ⟨wv, hwv_lay, hrv⟩ := hreach_r0 v
    have hconn_w := hlayer_conn r₀ hr₀ wu.1 wv.1 hwu_lay hwv_lay
    exact hru.trans (hconn_w.trans hrv.symm)

end Ring5Connectivity


end Papers.arxiv_2607_13677
