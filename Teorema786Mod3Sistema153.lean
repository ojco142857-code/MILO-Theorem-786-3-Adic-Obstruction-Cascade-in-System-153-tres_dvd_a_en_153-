import Mathlib.Data.ZMod.Basic

namespace CuadradosMagicos3x3.Nivel3.Seccion8_43.Sistema153

/--
Teorema #786 del Índice Maestro de MILO (`tres_dvd_a_en_153`).
Extracto puro autocontenido de `FORMAL_N3/Sistema153_8_43.lean` (líneas 135--146).
-/
theorem tres_dvd_a_en_153 (g F a : ℤ)
    (hF : ¬ (3 : ℤ) ∣ F)
    (hg3 : ¬ (3 : ℤ) ∣ g)
    (hg : g ^ 2 = F ^ 2 + 16 * a ^ 2) :
    (3 : ℤ) ∣ a := by
  have hm := congrArg (fun z : ℤ => (z : ZMod 3)) hg
  simp only [Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_ofNat] at hm
  have hF0 : (F : ZMod 3) ≠ 0 := fun h => hF ((ZMod.intCast_zmod_eq_zero_iff_dvd F 3).mp h)
  have hg0 : (g : ZMod 3) ≠ 0 := fun h => hg3 ((ZMod.intCast_zmod_eq_zero_iff_dvd g 3).mp h)
  have aux : ∀ x y z : ZMod 3, y ≠ 0 → x ≠ 0 → x ^ 2 = y ^ 2 + 16 * z ^ 2 → z = 0 := by decide
  have ha0 : (a : ZMod 3) = 0 := aux (g : ZMod 3) (F : ZMod 3) (a : ZMod 3) hF0 hg0 hm
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp ha0

#print axioms tres_dvd_a_en_153

end CuadradosMagicos3x3.Nivel3.Seccion8_43.Sistema153
