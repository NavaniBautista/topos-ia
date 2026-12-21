<p align="center">
  <a href="Seminario/Sesion01/NOTAS.md"><img src="docs/imagenes/portada.png" width="100%" alt="Topos-IA. Cuatro pares de dato y ruido se agrupan según la copia del dato o según el resultado de aplicar XOR."></a>
</p>

<p align="center">
  <strong><a href="Seminario/Sesion01/NOTAS.md">Empezar la primera sesión</a></strong> &nbsp;·&nbsp;
  <a href="docs/RELATO.md">Introducción</a> &nbsp;·&nbsp;
  <a href="docs/bb/README.md">Artículo en español</a> &nbsp;·&nbsp;
  <a href="ToposIA/Main.lean#L90">Teorema principal</a> &nbsp;·&nbsp;
  <a href="docs/INSTALAR.md">Instalación</a>
</p>

**¿Puede una capa olvidar lo que sus entradas sabían juntas?** En la figura, cada par contiene un dato y un bit de ruido. Arriba, el color de cada grupo identifica el dato. Abajo, cada resultado de la operación XOR reúne una muestra azul y otra morada. Si los cuatro pares son equiprobables, observar esa salida aporta **cero información** sobre el dato.

Puedes [repetir el cálculo con Python](Seminario/Sesion01/laboratorio.py), [leer la demostración en Lean](ToposIA/Examples/XorNet.lean#L239-L257) y después cambiar la probabilidad del ruido. El laboratorio permite comparar los dos casos.

```sh
python3 Seminario/Sesion01/laboratorio.py
```

## El topos de una red neuronal

**Jorge Navani Bautista Serrano** · Investigador independiente

**Topos-IA** formaliza en Lean 4 y Mathlib resultados de [*Topos and Stacks of Deep Neural Networks*](https://arxiv.org/abs/2106.14587), de Belfiore y Bennequin. Una red neuronal define un sitio y un topos. Su funcionamiento se describe mediante una pregavilla. Con datos sobre la red se puede preguntar qué proposiciones decide cada capa y cuánta información conserva.

La biblioteca [ToposIA](ToposIA/) desarrolla la teoría para una red con datos. La biblioteca [BB](BB/) contiene una versión formal de cada uno de los 48 enunciados numerados del artículo. El [mapa de resultados](docs/MAPA_BB.md) distingue las demostraciones, las correcciones y los casos particulares. Las dos bibliotecas se verifican sin `sorry` y con los axiomas estándar de Lean.

## Tres redes para explorar

<p align="center">
  <a href="ToposIA/Examples/XorNet.lean"><img src="docs/imagenes/ruido.png" width="265" alt="Red con ruido. El dato llega a una copia y también a una fusión XOR."></a>
  <a href="ToposIA/Examples/TipNet.lean"><img src="docs/imagenes/puntas.png" width="265" alt="Red con puntas dependientes. La capa 1 copia la entrada y la capa 2 calcula su conjunción."></a>
  <a href="ToposIA/Errata.lean"><img src="docs/imagenes/residual.png" width="265" alt="Bloque residual de cuatro capas con una conexión directa desde 1 hasta 3."></a>
</p>

1. **[Dato y ruido](ToposIA/Examples/XorNet.lean)**. La capa 3 copia el dato. La 2 recibe el dato y el ruido, pero solo devuelve si son distintos. ¿Qué puede decidir cada una?
2. **[Puntas dependientes](ToposIA/Examples/TipNet.lean)**. La capa 1 copia la 0. La 2 calcula la conjunción de ambas. ¿Puede valer 1 la capa 2 cuando la 0 vale 0?
3. **[Bloque residual](ToposIA/Errata.lean)**. Hay dos caminos de la capa 1 a la 3. ¿Qué condiciones impone el atajo al describir la red como una pregavilla?

## Por dónde empezar

El [seminario](Seminario/README.md) está pensado para un público mixto de matemáticas y aprendizaje automático. Para empezar basta con álgebra lineal y órdenes parciales.

| Si quieres… | Abre |
| --- | --- |
| Entender la pregunta sin instalar Lean | [El relato](docs/RELATO.md) y la [guía de las diez sesiones](docs/GUIA.md) |
| Trabajar la primera sesión completa | [Notas](Seminario/Sesion01/NOTAS.md) · [Demostración](Seminario/Sesion01/Demo.lean) · [Ocho ejercicios](Seminario/Sesion01/Ejercicios.lean) · [Soluciones](Seminario/Sesion01/Soluciones.lean) |
| Seguir el artículo por su numeración | [Lectura en español](docs/bb/README.md) · [Mapa de resultados](docs/MAPA_BB.md) · [Índice en Lean](BB/Paper.lean) |
| Traducir la notación entre el artículo y Lean | [Notación y glosario español–inglés](docs/NOTACION.md) |
| Reproducir la verificación | [Instalación](docs/INSTALAR.md) · [Procedimiento](scripts/verify.sh) · [Ejecuciones en GitHub](https://github.com/NavaniBautista/topos-ia/actions/workflows/verify.yml) |

La primera sesión tiene el material práctico completo. La [guía](docs/GUIA.md) desarrolla el recorrido de diez sesiones. El [plan de cierre](PLAN_CIERRE.md) y el [archivo de revisiones](docs/historia/) documentan el trabajo pendiente y las decisiones anteriores.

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
