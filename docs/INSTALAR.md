# Instalación

Se necesitan git, Python 3 y elan, el instalador de Lean. Python sólo usa la biblioteca estándar (probado con 3.14.4).
En disco ocupa unos 11 GB, casi todo Mathlib.

## 1. Lean, con elan

```sh
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
source "$HOME/.elan/env"      # o abre otra terminal
```

No hay que escoger la versión de Lean: el archivo `lean-toolchain` del repositorio fija `leanprover/lean4:v4.33.1`,
y elan la descarga la primera vez que se usa.

## 2. Mathlib, ya compilado

Dentro de la carpeta del repositorio:

```sh
lake exe cache get
```

Esto descarga Mathlib (commit `0df444a3`) ya compilado. Sin este paso, `lake build` compilaría Mathlib entero, que es
mucho más lento.

## 3. Compilar y verificar

```sh
lake build                          # la biblioteca ToposIA
./build.sh                          # compilación estricta de ToposIA y de BB (ver abajo)
bash scripts/verify.sh              # la verificación completa
MUTATION=1 bash scripts/verify.sh   # además, las pruebas de mutación
```

* `build.sh` compila con los linters de Mathlib y trata toda advertencia como error. Además prohíbe `sorry`,
  `axiom` y `native_decide`, exige sólo los axiomas estándar y vuelve a verificar cada módulo con `leanchecker`.
  También comprueba que exista cada nombre citado en la documentación. Compila la biblioteca `BB` un módulo a la
  vez: cada uno importa Mathlib entero y puede usar casi 8 GB, y `lake build BB` compilaría varios en paralelo.
* `scripts/verify.sh` hace lo anterior y además:
  * compara los enunciados con los congelados;
  * corre `#lint` y los testigos de no vacuidad;
  * corre el oráculo independiente en Python;
  * comprueba que las figuras y las citas de la documentación estén al día y que los imports sean mínimos.
* Termina con `VERIFY: ALL GREEN` si todo pasa.

Para comprobar sólo el lado de Python: `python3 scripts/oracle.py 50`.

## Medido en la máquina de referencia

Intel i5-13600KF (20 hilos), WSL2 con 54 GB de memoria visible, Linux 6.18. Diciembre de 2026.

| Qué | Medida |
|---|---|
| Lean 4.33.1 (`~/.elan/toolchains`) | 2.9 GB |
| Mathlib y sus dependencias (`.lake/packages`) | 7.6 GB, de los cuales Mathlib ocupa 7.2 GB |
| las bibliotecas compiladas (`.lake/build`, `ToposIA` y `BB`) | 305 MB |
| `lake build` (`ToposIA`) desde cero, con Mathlib ya descargado | 13 a 16 s (13.5 s en la última medida) |
| memoria durante esa compilación | pico de 3.4 GB usados en todo el sistema (1.4 GB antes de empezar); el proceso más grande, 3.0 GB residentes |
| la biblioteca `BB` desde cero, un módulo a la vez (como `build.sh`) | 4 min 20 s (260 s) |
| memoria durante esa compilación | el proceso más grande, 7.6 GB residentes (`BB/LewisDNN.lean`, 20 s) |
| `bash scripts/verify.sh`, con todo ya compilado | 9 min 29 s |
| pruebas de mutación (63 mutantes, todos detectados) | 2 min 32 s |
| descargas (elan, Lean, Mathlib) | sin medir: dependen de la conexión |

## Notas para Windows con WSL2

* **Clona dentro de Linux** (por ejemplo, en `~/`), no en `/mnt/c/...`. Desde WSL, el acceso a los archivos de
  Windows es mucho más lento.
* **Pon un tope a la memoria de WSL2**, para que una compilación no deje a Windows sin memoria. En el archivo
  `%UserProfile%\.wslconfig` de Windows:

  ```ini
  [wsl2]
  memory=16GB
  ```

  Escoge un valor por debajo de la memoria física y de al menos 12 GB: la compilación de `ToposIA` usó a lo más
  3.4 GB, y la de `BB`, hasta 7.6 GB en un solo proceso (tabla de arriba). Aplica el cambio con `wsl --shutdown`
  desde Windows.
* **Compila con `nice`** (`nice lake build`) si quieres que el escritorio siga respondiendo.
* **Editor**: VS Code con la extensión *Lean 4*. Abre la carpeta desde la terminal de WSL con `code .`.

## Si algo falla

* **`lake build` empieza a compilar Mathlib**: faltó `lake exe cache get`. Interrumpe la compilación y córrelo.
* **Otra versión de Lean**: `elan show`, dentro de la carpeta, debe indicar `leanprover/lean4:v4.33.1` como
  activa.
* **`STATEMENTS CHANGED`** en `verify.sh`: cambió el enunciado de un teorema. Si fue a propósito, regístralo en
  [historia/CAMBIOS_DE_ENUNCIADOS.md](historia/CAMBIOS_DE_ENUNCIADOS.md) y sigue las instrucciones que imprime el
  script.
* **`STALE QUOTE`** o **`STALE FIGURE`**: la documentación cita un enunciado que ya no existe, o una figura no
  corresponde al código. Corrige la cita, o vuelve a generar las figuras con `python3 scripts/figuras.py`.
