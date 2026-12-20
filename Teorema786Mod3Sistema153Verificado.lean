import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

namespace CuadradosMagicos3x3.Teorema786

/--
Teorema #786 del Índice Maestro de MILO (`tres_dvd_a_en_153`, Sección 8.43,
`FORMAL_N3/Sistema153_8_43.lean` líneas 135--146).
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

/--
Motor 1 (Refinamiento sin la hipótesis `hg3`):
Bajo `g^2 = F^2 + 16*a^2`, la sola hipótesis `¬ (3 ∣ F)` fuerza simultáneamente
`3 ∣ a` y `¬ (3 ∣ g)`.
-/
theorem refinamiento_sin_hg3_en_153 (g F a : ℤ)
    (hF : ¬ (3 : ℤ) ∣ F)
    (hg : g ^ 2 = F ^ 2 + 16 * a ^ 2) :
    (3 : ℤ) ∣ a ∧ ¬ (3 : ℤ) ∣ g := by
  have hm := congrArg (fun z : ℤ => (z : ZMod 3)) hg
  simp only [Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_ofNat] at hm
  have hF0 : (F : ZMod 3) ≠ 0 := fun h => hF ((ZMod.intCast_zmod_eq_zero_iff_dvd F 3).mp h)
  have aux : ∀ x y z : ZMod 3, y ≠ 0 → x ^ 2 = y ^ 2 + 16 * z ^ 2 → z = 0 ∧ x ≠ 0 := by decide
  obtain ⟨ha0, hg0⟩ := aux (g : ZMod 3) (F : ZMod 3) (a : ZMod 3) hF0 hm
  refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp ha0, ?_⟩
  intro hg3
  exact hg0 ((ZMod.intCast_zmod_eq_zero_iff_dvd g 3).mpr hg3)

/--
Motor 2 (Generalización pitagórica módulo 3):
Para cualquier coeficiente entero `c` con `¬ (3 ∣ c)`, si `¬ (3 ∣ F)`, `¬ (3 ∣ g)` y
`g^2 = F^2 + c * a^2`, entonces necesariamente `3 ∣ a`.
-/
theorem generalizacion_pitagorica_mod3 (g F a c : ℤ)
    (hF : ¬ (3 : ℤ) ∣ F)
    (hg3 : ¬ (3 : ℤ) ∣ g)
    (hc3 : ¬ (3 : ℤ) ∣ c)
    (hg : g ^ 2 = F ^ 2 + c * a ^ 2) :
    (3 : ℤ) ∣ a := by
  have hm := congrArg (fun z : ℤ => (z : ZMod 3)) hg
  simp only [Int.cast_pow, Int.cast_add, Int.cast_mul] at hm
  have hF0 : (F : ZMod 3) ≠ 0 := fun h => hF ((ZMod.intCast_zmod_eq_zero_iff_dvd F 3).mp h)
  have hg0 : (g : ZMod 3) ≠ 0 := fun h => hg3 ((ZMod.intCast_zmod_eq_zero_iff_dvd g 3).mp h)
  have hc0 : (c : ZMod 3) ≠ 0 := fun h => hc3 ((ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mp h)
  have aux : ∀ x y z w : ZMod 3,
      y ≠ 0 → x ≠ 0 → w ≠ 0 → x ^ 2 = y ^ 2 + w * z ^ 2 → z = 0 := by decide
  have ha0 : (a : ZMod 3) = 0 := aux (g : ZMod 3) (F : ZMod 3) (a : ZMod 3) (c : ZMod 3) hF0 hg0 hc0 hm
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp ha0

/--
Motor 3 (Cascada 3-ádica completa sobre el Sistema 153 acoplado):
Con `¬ (3 ∣ F)` y las tres ecuaciones del Sistema 153 (`g^2 = F^2 + 16*a^2`,
`b^2 = F^2 - 34*a^2`, `KA^2 = 16*F^2 + 306*a^2`), se fuerza simultáneamente:
`3 ∣ a`, `¬ (3 ∣ g)`, `¬ (3 ∣ b)`, `¬ (3 ∣ KA)`, `144 ∣ (g^2 - F^2)`,
`306 ∣ (F^2 - b^2)` y `2754 ∣ (KA^2 - 16*F^2)`.
-/
theorem cascada_sistema153_desde_mod3 (g b KA F a : ℤ)
    (hF : ¬ (3 : ℤ) ∣ F)
    (hg : g ^ 2 = F ^ 2 + 16 * a ^ 2)
    (hb : b ^ 2 = F ^ 2 - 34 * a ^ 2)
    (hKA : KA ^ 2 = 16 * F ^ 2 + 306 * a ^ 2) :
    (3 : ℤ) ∣ a ∧
    ¬ (3 : ℤ) ∣ g ∧
    ¬ (3 : ℤ) ∣ b ∧
    ¬ (3 : ℤ) ∣ KA ∧
    (144 : ℤ) ∣ (g ^ 2 - F ^ 2) ∧
    (306 : ℤ) ∣ (F ^ 2 - b ^ 2) ∧
    (2754 : ℤ) ∣ (KA ^ 2 - 16 * F ^ 2) := by
  obtain ⟨ha3, hg3⟩ := refinamiento_sin_hg3_en_153 g F a hF hg
  obtain ⟨a0, rfl⟩ := ha3
  have hb3 : ¬ (3 : ℤ) ∣ b := by
    intro hb_dvd
    obtain ⟨b0, rfl⟩ := hb_dvd
    have hF3 : (3 : ℤ) ∣ F ^ 2 := ⟨3 * b0 ^ 2 + 102 * a0 ^ 2, by linarith⟩
    have hm : (F : ZMod 3) ^ 2 = 0 := by
      have h0 : ((F ^ 2 : ℤ) : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (F ^ 2) 3).mpr hF3
      simpa [Int.cast_pow] using h0
    have aux0 : ∀ y : ZMod 3, y ^ 2 = 0 → y = 0 := by decide
    exact hF ((ZMod.intCast_zmod_eq_zero_iff_dvd F 3).mp (aux0 (F : ZMod 3) hm))
  have hKA3 : ¬ (3 : ℤ) ∣ KA := by
    intro hKA_dvd
    obtain ⟨k0, rfl⟩ := hKA_dvd
    have h16F : (3 : ℤ) ∣ 16 * F ^ 2 := ⟨3 * k0 ^ 2 - 918 * a0 ^ 2, by linarith⟩
    have hm : (16 : ZMod 3) * (F : ZMod 3) ^ 2 = 0 := by
      have h0 : ((16 * F ^ 2 : ℤ) : ZMod 3) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (16 * F ^ 2) 3).mpr h16F
      simpa [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using h0
    have aux16 : ∀ y : ZMod 3, (16 : ZMod 3) * y ^ 2 = 0 → y = 0 := by decide
    exact hF ((ZMod.intCast_zmod_eq_zero_iff_dvd F 3).mp (aux16 (F : ZMod 3) hm))
  refine ⟨⟨a0, rfl⟩, hg3, hb3, hKA3, ?_, ?_, ?_⟩
  · exact ⟨a0 ^ 2, by linarith⟩
  · exact ⟨a0 ^ 2, by linarith⟩
  · exact ⟨a0 ^ 2, by linarith⟩

/--
Motor 4 (Necesidad estricta de `¬ (3 ∣ F)` y contraste con `c ≡ 2 (mod 3)`):
1. El testigo `(g, F, a) = (5, 3, 1)` muestra que omitir `¬ (3 ∣ F)` invalida `3 ∣ a`.
2. El testigo `(g, F, a, c) = (3, 1, 2, 2)` muestra que cuando `c ≡ 2 (mod 3)` la hipótesis
   `¬ (3 ∣ g)` sí es estrictamente necesaria.
-/
theorem necesidad_y_contraste_teorema_786 :
    ((5 : ℤ) ^ 2 = 3 ^ 2 + 16 * 1 ^ 2 ∧ ¬ (3 : ℤ) ∣ 5 ∧ (3 : ℤ) ∣ 3 ∧ ¬ (3 : ℤ) ∣ 1) ∧
    ((3 : ℤ) ^ 2 = 1 ^ 2 + 2 * 2 ^ 2 ∧ ¬ (3 : ℤ) ∣ 1 ∧ ¬ (3 : ℤ) ∣ 2 ∧ (3 : ℤ) ∣ 3) := by
  refine ⟨⟨by omega, ?_, ⟨1, by omega⟩, ?_⟩, ⟨by omega, ?_, ?_, ⟨1, by omega⟩⟩⟩
  · rintro ⟨k, hk⟩; omega
  · rintro ⟨k, hk⟩; omega
  · rintro ⟨k, hk⟩; omega
  · rintro ⟨k, hk⟩; omega

/--
Teorema Maestro integrado del Teorema #786 (`tres_dvd_a_en_153`):
Reúne el extracto puro, el refinamiento sin `hg3`, la generalización pitagórica módulo 3,
la cascada completa sobre el Sistema 153 y los testigos exactos de necesidad y contraste.
-/
theorem teorema_786_maestro :
    (∀ g F a : ℤ, ¬ (3 : ℤ) ∣ F → g ^ 2 = F ^ 2 + 16 * a ^ 2 → (3 : ℤ) ∣ a ∧ ¬ (3 : ℤ) ∣ g) ∧
    (∀ g F a c : ℤ, ¬ (3 : ℤ) ∣ F → ¬ (3 : ℤ) ∣ g → ¬ (3 : ℤ) ∣ c →
      g ^ 2 = F ^ 2 + c * a ^ 2 → (3 : ℤ) ∣ a) ∧
    (∀ g b KA F a : ℤ, ¬ (3 : ℤ) ∣ F →
      g ^ 2 = F ^ 2 + 16 * a ^ 2 →
      b ^ 2 = F ^ 2 - 34 * a ^ 2 →
      KA ^ 2 = 16 * F ^ 2 + 306 * a ^ 2 →
      (144 : ℤ) ∣ (g ^ 2 - F ^ 2) ∧ (306 : ℤ) ∣ (F ^ 2 - b ^ 2) ∧ (2754 : ℤ) ∣ (KA ^ 2 - 16 * F ^ 2)) ∧
    (((5 : ℤ) ^ 2 = 3 ^ 2 + 16 * 1 ^ 2 ∧ ¬ (3 : ℤ) ∣ 1) ∧
     ((3 : ℤ) ^ 2 = 1 ^ 2 + 2 * 2 ^ 2 ∧ ¬ (3 : ℤ) ∣ 2)) := by
  refine ⟨refinamiento_sin_hg3_en_153, generalizacion_pitagorica_mod3, ?_, ?_⟩
  · intro g b KA F a hF hg hb hKA
    have hc := cascada_sistema153_desde_mod3 g b KA F a hF hg hb hKA
    exact ⟨hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2⟩
  · have hn := necesidad_y_contraste_teorema_786
    exact ⟨⟨hn.1.1, hn.1.2.2.2⟩, ⟨hn.2.1, hn.2.2.2.1⟩⟩

#print axioms tres_dvd_a_en_153
#print axioms refinamiento_sin_hg3_en_153
#print axioms generalizacion_pitagorica_mod3
#print axioms cascada_sistema153_desde_mod3
#print axioms necesidad_y_contraste_teorema_786
#print axioms teorema_786_maestro

end CuadradosMagicos3x3.Teorema786
