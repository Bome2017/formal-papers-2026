module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dömötör Pálvölgyi, "Note on
   polychromatic coloring of hereditary hypergraph families II", arXiv:2604.24412v1,
   https://arxiv.org/abs/2604.24412v1. Original paper copyright (c) 2026 Dömötör Pálvölgyi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24412.FiniteChecker

/-!
# Finite Witness Shard `1` of `8` for `h = 8` (`n = 23`)

This module verifies top-`3`-bit shard `1` (`highMask 20 S = 1048576`) for `PropertyK1`,
`PropertyK2`, and `(appendixFamily 8 3 470000).card` on `Fin 23`.

## Main declarations

- `Papers.arxiv_2604_24412.propertyK1_h8_shard1`
- `Papers.arxiv_2604_24412.propertyK2_h8_shard1`
- `Papers.arxiv_2604_24412.card_h8_shard1`

## Source correspondence

- `h_heavy_polychromatic_paper_final_v11.tex`, Appendix A
  (`\label{app:finite}`, Lemma `\ref{lem:small}`): `h = 8` exhaustive verification, shard `1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_24412

private theorem propertyK1_h8_shard1_l0 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 6 1048576 = true := by decide

private theorem propertyK1_h8_shard1_l1 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 5 1114112 = true := by decide

private theorem propertyK1_h8_shard1_l2 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 5 1179648 = true := by decide

private theorem propertyK1_h8_shard1_l3 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 1245184 = true := by decide

private theorem propertyK1_h8_shard1_l4 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 5 1310720 = true := by decide

private theorem propertyK1_h8_shard1_l5 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 1376256 = true := by decide

private theorem propertyK1_h8_shard1_l6 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 1441792 = true := by decide

private theorem propertyK1_h8_shard1_l7 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 1507328 = true := by decide

private theorem propertyK1_h8_shard1_l8 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 5 1572864 = true := by decide

private theorem propertyK1_h8_shard1_l9 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 1638400 = true := by decide

private theorem propertyK1_h8_shard1_l10 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 1703936 = true := by decide

private theorem propertyK1_h8_shard1_l11 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 1769472 = true := by decide

private theorem propertyK1_h8_shard1_l12 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 1835008 = true := by decide

private theorem propertyK1_h8_shard1_l13 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 1900544 = true := by decide

private theorem propertyK1_h8_shard1_l14 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 1966080 = true := by decide

private theorem propertyK1_h8_shard1_l15 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 2 2031616 = true := by decide

/-- Shard `1` of `PropertyK1` on `appendixFamily 8 3 470000` (`n = 23`). -/
theorem propertyK1_h8_shard1 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 20 6 1048576 = true :=
  (recAll_step (recAll_step (recAll_step (recAll_step propertyK1_h8_shard1_l0
    propertyK1_h8_shard1_l1) (recAll_step propertyK1_h8_shard1_l2 propertyK1_h8_shard1_l3))
    (recAll_step (recAll_step propertyK1_h8_shard1_l4 propertyK1_h8_shard1_l5) (recAll_step
    propertyK1_h8_shard1_l6 propertyK1_h8_shard1_l7))) (recAll_step (recAll_step (recAll_step
    propertyK1_h8_shard1_l8 propertyK1_h8_shard1_l9) (recAll_step propertyK1_h8_shard1_l10
    propertyK1_h8_shard1_l11)) (recAll_step (recAll_step propertyK1_h8_shard1_l12
    propertyK1_h8_shard1_l13) (recAll_step propertyK1_h8_shard1_l14 propertyK1_h8_shard1_l15))))

private theorem propertyK2_h8_shard1_l0 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 15 1048576 = true := by decide

private theorem propertyK2_h8_shard1_l1 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 14 1114112 = true := by decide

private theorem propertyK2_h8_shard1_l2 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 14 1179648 = true := by decide

private theorem propertyK2_h8_shard1_l3 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 13 1245184 = true := by decide

private theorem propertyK2_h8_shard1_l4 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 14 1310720 = true := by decide

private theorem propertyK2_h8_shard1_l5 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 13 1376256 = true := by decide

private theorem propertyK2_h8_shard1_l6 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 13 1441792 = true := by decide

private theorem propertyK2_h8_shard1_l7 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 12 1507328 = true := by decide

private theorem propertyK2_h8_shard1_l8 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 14 1572864 = true := by decide

private theorem propertyK2_h8_shard1_l9 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 13 1638400 = true := by decide

private theorem propertyK2_h8_shard1_l10 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 13 1703936 = true := by decide

private theorem propertyK2_h8_shard1_l11 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 12 1769472 = true := by decide

private theorem propertyK2_h8_shard1_l12 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 13 1835008 = true := by decide

private theorem propertyK2_h8_shard1_l13 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 12 1900544 = true := by decide

private theorem propertyK2_h8_shard1_l14 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 12 1966080 = true := by decide

private theorem propertyK2_h8_shard1_l15 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 11 2031616 = true := by decide

/-- Shard `1` of `PropertyK2` on `appendixFamily 8 3 470000` (`n = 23`). -/
theorem propertyK2_h8_shard1 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 20 15 1048576 = true :=
  (recAll_step (recAll_step (recAll_step (recAll_step propertyK2_h8_shard1_l0
    propertyK2_h8_shard1_l1) (recAll_step propertyK2_h8_shard1_l2 propertyK2_h8_shard1_l3))
    (recAll_step (recAll_step propertyK2_h8_shard1_l4 propertyK2_h8_shard1_l5) (recAll_step
    propertyK2_h8_shard1_l6 propertyK2_h8_shard1_l7))) (recAll_step (recAll_step (recAll_step
    propertyK2_h8_shard1_l8 propertyK2_h8_shard1_l9) (recAll_step propertyK2_h8_shard1_l10
    propertyK2_h8_shard1_l11)) (recAll_step (recAll_step propertyK2_h8_shard1_l12
    propertyK2_h8_shard1_l13) (recAll_step propertyK2_h8_shard1_l14 propertyK2_h8_shard1_l15))))

private theorem card_h8_shard1_l0 :
    recCount (appendixMaskMem 3 470000) 16 7 1048576 = 5360 := by decide

private theorem card_h8_shard1_l1 :
    recCount (appendixMaskMem 3 470000) 16 6 1114112 = 3783 := by decide

private theorem card_h8_shard1_l2 :
    recCount (appendixMaskMem 3 470000) 16 6 1179648 = 3825 := by decide

private theorem card_h8_shard1_l3 :
    recCount (appendixMaskMem 3 470000) 16 5 1245184 = 2121 := by decide

private theorem card_h8_shard1_l4 :
    recCount (appendixMaskMem 3 470000) 16 6 1310720 = 3701 := by decide

private theorem card_h8_shard1_l5 :
    recCount (appendixMaskMem 3 470000) 16 5 1376256 = 2129 := by decide

private theorem card_h8_shard1_l6 :
    recCount (appendixMaskMem 3 470000) 16 5 1441792 = 2048 := by decide

private theorem card_h8_shard1_l7 :
    recCount (appendixMaskMem 3 470000) 16 4 1507328 = 880 := by decide

private theorem card_h8_shard1_l8 :
    recCount (appendixMaskMem 3 470000) 16 6 1572864 = 3805 := by decide

private theorem card_h8_shard1_l9 :
    recCount (appendixMaskMem 3 470000) 16 5 1638400 = 2128 := by decide

private theorem card_h8_shard1_l10 :
    recCount (appendixMaskMem 3 470000) 16 5 1703936 = 2044 := by decide

private theorem card_h8_shard1_l11 :
    recCount (appendixMaskMem 3 470000) 16 4 1769472 = 852 := by decide

private theorem card_h8_shard1_l12 :
    recCount (appendixMaskMem 3 470000) 16 5 1835008 = 2012 := by decide

private theorem card_h8_shard1_l13 :
    recCount (appendixMaskMem 3 470000) 16 4 1900544 = 848 := by decide

private theorem card_h8_shard1_l14 :
    recCount (appendixMaskMem 3 470000) 16 4 1966080 = 830 := by decide

private theorem card_h8_shard1_l15 :
    recCount (appendixMaskMem 3 470000) 16 3 2031616 = 274 := by decide

/-- Shard `1` subset count (`36640`) for `appendixFamily 8 3 470000`. -/
theorem card_h8_shard1 :
    recCount (appendixMaskMem 3 470000) 20 7 1048576 = 36640 :=
  (recCount_step (recCount_step (recCount_step (recCount_step card_h8_shard1_l0 card_h8_shard1_l1
    rfl) (recCount_step card_h8_shard1_l2 card_h8_shard1_l3 rfl) rfl) (recCount_step
    (recCount_step card_h8_shard1_l4 card_h8_shard1_l5 rfl) (recCount_step card_h8_shard1_l6
    card_h8_shard1_l7 rfl) rfl) rfl) (recCount_step (recCount_step (recCount_step
    card_h8_shard1_l8 card_h8_shard1_l9 rfl) (recCount_step card_h8_shard1_l10 card_h8_shard1_l11
    rfl) rfl) (recCount_step (recCount_step card_h8_shard1_l12 card_h8_shard1_l13 rfl)
    (recCount_step card_h8_shard1_l14 card_h8_shard1_l15 rfl) rfl) rfl) rfl)

end Papers.arxiv_2604_24412

end
