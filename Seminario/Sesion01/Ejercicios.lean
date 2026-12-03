/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import Seminario.Sesion01.Demo

/-!
# Sesión 1: ejercicios

Cada `sorry` es un ejercicio: bórralo y escribe la demostración. Las soluciones están en
`Seminario/Sesion01/Soluciones.lean`, con los mismos enunciados.

Herramientas: el lema de la capa `decided_layer_iff` (en `Demo.lean`); `run_0`, `run_1`, `run_2` y
`run_3`, las actividades de cada capa; `states_layer`, `decided_mono` y `lpt_le_tang`. Tácticas
útiles: `rw`, `simp`, `intro`, `exact`.
-/

namespace Seminario.Sesion01.Ejercicios

open Γ Γ.XorNet

/-- Ejercicio 1. **Lo que ve una capa.** La actividad de la fusión en la muestra `(1, 1)`. -/
theorem ejercicio_1 : val (run net (true, true)) 2 = false := by
  sorry

/-- Ejercicio 2a. **Estados de la fusión.** Las muestras `(0, 0)` y `(1, 1)` están en el mismo
estado de la capa 2… -/
theorem ejercicio_2a : states net (lpt 2) (false, false) (true, true) := by
  sorry

/-- Ejercicio 2b. …y las muestras `(0, 0)` y `(1, 0)` no. -/
theorem ejercicio_2b : ¬ states net (lpt 2) (false, false) (true, false) := by
  sorry

/-- Ejercicio 3. **El ruido no decide el dato.** Pista: el lema de la capa y `run_1`. -/
theorem ejercicio_3 : ¬ Decided net (lpt 1) P := by
  sorry

/-- Ejercicio 4. **La copia decide el dato.** Pista: imita el primer ejemplo de `Demo.lean`, con
`run_3` en lugar de `run_0`. -/
theorem ejercicio_4 : Decided net (lpt 3) P := by
  sorry

/-- Ejercicio 5. **La fusión decide `Q`** (`Q` = «`d xor n` es verdadero»). -/
theorem ejercicio_5 : Decided net (lpt 2) Q := by
  sorry

/-- Ejercicio 6. **Decidir sube.** Deduce del ejercicio 5 que la tang decide `Q`, sin usar
`decided_tang`. Pista: `decided_mono` y `lpt_le_tang`. -/
theorem ejercicio_6 : Decided net (tang conv_two) Q := by
  sorry

/-- Ejercicio 7. **Reto.** La copia sabe exactamente lo mismo que el dato: sus estados son los
mismos. Pista: `ext ω ω'`, y después `states_layer`, `run_0` y `run_3`. -/
theorem ejercicio_7 : states net (lpt 3) = states net (lpt 0) := by
  sorry

end Seminario.Sesion01.Ejercicios
