# Topos-IA: formalización en Lean 4

Jorge Navani Bautista Serrano, investigador independiente.

Una red neuronal es un grafo acíclico de capas. Siguiendo a Belfiore–Bennequin, con una lectura que corrige (con
demostración) las imprecisiones de su §1, el grafo define un **sitio** y un **topos**. La red con sus pesos
**funciona** como una pregavilla sobre ese sitio, y los datos que la recorren forman un cono sobre ella. De ese único
objeto se demuestra lo siguiente:

* **pegado:** en cada fusión, lo que sabe la tang es lo que saben sus puntas juntas;
* **el estado de una capa es su actividad**, y la derivada de la salida respecto a un peso es una suma sobre caminos
  (Lema 1.1 de BB, en modo directo);
* **lógica interna:** "existe un estado mezclado" es un subobjeto, y su valor de verdad es el conjunto de capas que
  no deciden;
* **lógica e información** a lo largo de la red: lo que decide un punto es una subálgebra booleana de `𝒫(Ω)` (los
  conjuntos medibles para sus estados), que crece hacia arriba;
* **simetría** en redes equivariantes;
* **una pérdida suave** (lógica cuantitativa de Flinkow et al.) que, a partir de la dureza `2 log |Ω|`, es negativa
  exactamente cuando la capa decide `P` (teorema del signo).

Un ejemplo concreto, con ruido como entrada, muestra que estos teoremas no son vacíos. El teorema que reúne todo es
`Γ.topos_ia` (`ToposIA/Main.lean`).

Ver [docs/historia/ANALISIS.md](docs/historia/ANALISIS.md) para tres cosas: las imprecisiones corregidas, la tabla
de resultados y los huecos (resueltos y abiertos). La auditoría más reciente está en
[docs/historia/AUDITORIA_FINAL.md](docs/historia/AUDITORIA_FINAL.md) y el plan vigente en
[PLAN_SEMINARIO.md](PLAN_SEMINARIO.md).

## Compilar y verificar

```sh
lake exe cache get
./build.sh                    # compila con los linters de Mathlib (advertencia = error), prohíbe
                              # sorry/axiomas, audita axiomas, re-verifica con leanchecker y
                              # comprueba que cada nombre citado en la documentación exista
python3 scripts/mutation.py   # (lento) pruebas de mutación: romper definiciones clave debe fallar
```

Requiere Lean 4.33.1 (elan) y Mathlib `0df444a3`.

## Mapa de módulos

| Módulo | Contenido |
|---|---|
| `Site`, `Errata` | sitio `(C, J)`, `Sh(C,J) ≃ Sh(X)`, Thm 1.2; imprecisiones de BB §1 sobre el bloque residual `res` (incluido el producto en la tang) |
| `Generation`, `NetGeneration` | `J` es la topología generada por las bifurcaciones |
| `Backprop`, `Functioning` | pregavilla de funcionamiento `X^w`; secciones globales = pasos hacia adelante |
| `Data` | observables (cono sobre `X^w`) y estados |
| `Gluing` | estados, entropía e información en las fusiones |
| `Graded`, `DoubleNeg`, `Logic`, `Internal` | decidir, verdad graduada, subobjetos y valores de verdad del topos |
| `Entropy`, `VigneauxSite`, `Conditioning`, `Information` | entropía, información mutua, regla de la cadena |
| `Bridge` | lógica ↔ información: decidir `P` ⇒ información completa sobre `P` |
| `Invariance`, `Symmetry` | redes equivariantes (sólo el caso de grupos; los stacks de BB §2–3 quedan fuera) |
| `QLL`, `Learning`, `Trainable` | lógica cuantitativa, átomos suaves; pérdida `C^m` en los pesos de la red |
| `Star` | la gavilla de actividad en `A★`: pegado explícito de las puntas; `S(A) → S(A★)` inyectiva, no sobreyectiva |
| `Examples/XorNet`, `Examples/TipNet` | red `dato xor ruido` (la tang decide todo; la fusión destruye la información del dato; sinergia de Williams–Beer) y red `tn` (la tang no es el límite) |
| `Main` | el teorema `topos_ia` |

## Licencia

Copyright (C) 2026 Jorge Navani Bautista Serrano.

Este programa es software libre: puede redistribuirlo y/o modificarlo bajo los términos de la
**Licencia Pública General de GNU** publicada por la Free Software Foundation, ya sea la versión 3 de
la Licencia o (a su elección) cualquier versión posterior (**GPL-3.0-or-later**).

Este programa se distribuye con la esperanza de que sea útil, pero SIN NINGUNA GARANTÍA; ni siquiera
la garantía implícita de COMERCIABILIDAD o IDONEIDAD PARA UN PROPÓSITO PARTICULAR. Vea el texto
completo en [LICENSE](LICENSE) (versión oficial en inglés).
