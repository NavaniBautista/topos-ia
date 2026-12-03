# Topos-IA: el topos de una red neuronal, formalizado en Lean 4

Jorge Navani Bautista Serrano, investigador independiente.

**Qué es.** Una formalización en Lean 4 y Mathlib de *Topos and Stacks of Deep Neural Networks* (Belfiore–Bennequin,
arXiv:2106.14587). Una red neuronal define un sitio y un topos, y su funcionamiento es una pregavilla en ese sitio.
Los datos que recorren la red se leen de dos maneras: como lógica (qué decide cada capa) y como información (cuánto
sabe). La biblioteca principal, `ToposIA`, formaliza esa parte, la que se lee sobre una red con datos. La biblioteca
`BB` tiene una versión formal de cada uno de los 48 enunciados numerados del artículo. Las dos corrigen, con
demostración, las imprecisiones de BB. Todo está demostrado, sin `sorry` y con sólo los axiomas estándar.

**Para quién.** Para un seminario de diez sesiones con público mixto, de matemáticas y de aprendizaje automático.
Basta con álgebra lineal y órdenes parciales: el topos se construye en el camino.

**Por dónde empezar.**

* [docs/RELATO.md](docs/RELATO.md): lo que hacemos aquí, de principio a fin, en lenguaje llano. Empieza por aquí.
* [docs/MAPA_BB.md](docs/MAPA_BB.md): qué dice cada parte de BB y qué está demostrado.
* [docs/bb/](docs/bb/README.md): BB de principio a fin, en español, citando el Lean de cada resultado.
* [docs/GUIA.md](docs/GUIA.md): la teoría en el orden del seminario. Cada resultado trae su intuición, su enunciado,
  su enunciado en Lean y lo que NO dice.
* [docs/NOTACION.md](docs/NOTACION.md): la notación de BB, la de las notas y la de Lean, y un glosario
  español–inglés.
* [docs/INSTALAR.md](docs/INSTALAR.md): instalación, con espacio y tiempos medidos.
* [Seminario/](Seminario/): las notas, los ejercicios y los laboratorios de cada sesión.
* [PLAN_CIERRE.md](PLAN_CIERRE.md) es el plan vigente para terminar y publicar. Los planes, análisis y auditorías
  anteriores están en [docs/historia/](docs/historia/).

## Qué se demuestra

Todos los resultados son sobre una misma red con datos, `N : Net G Ω`:

* **la tang no es el límite de sus puntas**: la estrella `A★` es el límite desnudo, y la tang es ese límite con las
  ecuaciones entre las puntas (sesión 4);
* **pegado**: en cada fusión, lo que sabe la tang es lo que saben sus puntas juntas (sesión 5);
* lo que decide un punto es una **subálgebra booleana** de `𝒫(Ω)` que crece hacia arriba (sesión 5);
* **lógica interna**: el valor de verdad de «algún estado está mezclado» es el conjunto de puntos que no deciden
  (sesión 6);
* **decidir es tener información completa**: `I(y ; P) = H(P)`, y el recíproco vale si la ley carga todas las
  muestras (sesión 7);
* **funcionamiento semántico** (BB §2.3): la teoría que expresa cada punto es coherente entre capas, exactamente
  (3.24); la información lógica cruda de BB es la media de las verdades graduadas, y la de Carnap y Bar-Hillel,
  promediada sobre los datos, es la entropía de Shannon de los estados (sesiones 5 y 7);
* **simetría**: en una red equivariante, lo decidido es estable bajo el grupo (sesión 8);
* **una pérdida cuyo signo decide**: a partir de la dureza `2 log |Ω|`, la pérdida es negativa exactamente cuando
  el punto decide (sesión 9).

Un ejemplo con ruido, la red `xn`, muestra que nada de esto es vacío: la tang de la fusión decide toda proposición,
y, con ruido uniforme, la fusión `d xor n` no sabe nada del dato. `Γ.topos_ia` (`ToposIA/Main.lean`) reúne 20 de
estos enunciados como un mapa.

## Compilar y verificar

```sh
lake exe cache get            # Mathlib ya compilado
lake build                    # la biblioteca: 13 a 16 s en la máquina de referencia
bash scripts/verify.sh        # la verificación completa, con la biblioteca BB: 9 min 29 s
```

Requiere elan (Lean 4.33.1, Mathlib `0df444a3`) y Python 3. La verificación compila con los linters de Mathlib
(toda advertencia es un error). También audita los axiomas, revisa cada módulo con `leanchecker`, compara los
enunciados con los congelados, contrasta los ejemplos con un oráculo independiente en Python, y comprueba que las
figuras y las citas de la documentación correspondan a la biblioteca. Con `MUTATION=1`, además rompe 63 definiciones
clave y exige que cada mutante haga fallar la compilación (hoy fallan los 63).

## Mapa de módulos

| Módulo | Contenido | Sesión |
|---|---|---|
| `Examples/XorNet`, `Examples/TipNet` | la red `xn` (dato xor ruido) y la red `tn` (la tang no es el límite) | 1, 4 |
| `Site`, `Errata` | Γ̄, el poset X, la topología J, `Sh(C,J) ≃ Sh(X)`, el Thm 1.2; imprecisiones de BB §1 en el bloque residual `res` | 2, 3 |
| `Generation`, `NetGeneration` | J es la topología generada por los forks (Caramello–Lafforgue) | 3 |
| `Functioning`, `Gluing`, `Star` | la pregavilla de funcionamiento `X^w`; secciones globales = pasos hacia adelante; la tang y la estrella | 4 |
| `Data`, `Logic`, `Graded` | observables, estados, decidir; la pregavilla de álgebras booleanas | 5 |
| `Internal`, `DoubleNeg` | subobjetos, valores de verdad, doble negación | 6 |
| `Entropy`, `VigneauxSite`, `Conditioning`, `Information`, `Bridge` | entropía, cociclo, información mutua; decidir = información completa | 7 |
| `Invariance`, `Symmetry` | conjuntos invariantes, convoluciones, redes equivariantes | 8 |
| `Backprop`, `Trainable`, `QLL`, `Learning` | Lema 1.1, suavidad en los pesos, lógica cuantitativa, el teorema del signo | 9 |
| `SemanticFunctioning` | el funcionamiento semántico de BB sobre datos: la teoría de cada punto, la información cruda, lo que viaja entre capas; Carnap y Bar-Hillel | 5, 7 |
| `Main` | el mapa `Γ.topos_ia` | — |

La biblioteca `BB` (`BB/`, 39 módulos) sigue el orden del artículo. Su índice, con la numeración de BB, es
`BB/Paper.lean`, y su lectura en prosa, [docs/bb](docs/bb/README.md).

## Límites

* Decidir es exacto, y sin colisiones todo se decide (`decided_of_injective`). Con actividades reales, pesos
  genéricos y activaciones estrictamente monótonas, dos entradas distintas no dan la misma actividad. La noción es
  informativa con actividades discretas, ruido acotado o estados agrupados; la información es su versión graduada
  ([docs/RELATO.md](docs/RELATO.md), §6).
* La biblioteca principal no es todo BB: tiene el capítulo 1, el caso de los grupos de §2.1 y lo que se lee sobre
  datos de §2.3 y §3.1–3.4. El resto está en la biblioteca `BB`, a veces en un modelo o en un caso particular. No
  están formalizados el capítulo 5 y §4.5, que son programas; la sintaxis de la teoría de tipos del Thm 2.3; la
  teoría de los despliegues universales que sostiene el Thm 4.1, ni las pilas con `Cat` en lugar de grupoides
  ([docs/bb](docs/bb/README.md)).
* El espacio de muestras Ω es finito.
* De la cohomología de la información sólo está la mitad fácil: `H¹` generado por `H` no está demostrado.
* Nada dice que entrenar baje la pérdida, ni que los estados suaves tiendan a los duros.
* La lógica se calcula en las pregavillas en X. Su transporte a `Sh(C, J)` no está formalizado.

La sesión 10 de la guía enumera estos problemas como proyectos.

## Licencia

Copyright (C) 2026 Jorge Navani Bautista Serrano.

Este programa es software libre: puede redistribuirlo y/o modificarlo bajo los términos de la
**Licencia Pública General de GNU** publicada por la Free Software Foundation, ya sea la versión 3 de
la Licencia o (a su elección) cualquier versión posterior (**GPL-3.0-or-later**).

Este programa se distribuye con la esperanza de que sea útil, pero SIN NINGUNA GARANTÍA; ni siquiera
la garantía implícita de COMERCIABILIDAD o IDONEIDAD PARA UN PROPÓSITO PARTICULAR. Vea el texto
completo en [LICENSE](LICENSE) (versión oficial en inglés).
